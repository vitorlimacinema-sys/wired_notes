#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
NOTES — sticker de to-do list + pomodoro (visual pixel art, player estilo anos 90).

Arquivo único: a arte (Lain dormindo / acordada), a fonte pixel e os sons são gerados aqui dentro.
Requisito: Python 3.9+ com tkinter (já vem no Windows). Não precisa de pip, imagens ou Pillow.

Rodar:    python notes_sticker.py
Opções:   --zoom 2          tamanho da janela (1 a 3; aceita decimais, ex. 1.5; padrão = automático)
          --focus 25 --short 5 --long 15 --every 4    tempos do pomodoro (minutos)
          --data caminho.json     onde salvar as tarefas
          --autostart on|off      liga/desliga o início junto com o Windows

Como funciona:
  ▶ PLAY     inicia o foco na tarefa selecionada — a Lain acorda
  ⏸ PAUSE    pausa / retoma (a Lain volta a dormir enquanto estiver parado)
  ⏹ STOP     cancela o pomodoro
  ◀ ▶        seleciona a tarefa anterior / próxima
  To-Do List ▼   abre o menu: trocar/criar/renomear/apagar listas, som, início com o Windows
  _ (min)    recolhe o sticker · □ (max) fixa por cima das outras · X salva e fecha
Tarefas: clique no quadrado = concluir · duplo clique = editar (ou criar, no espaço vazio) ·
botão direito = menu · roda do mouse = rolar · Espaço = play/pause · Setas = selecionar ·
Enter = editar · Ctrl+N = nova · X = concluir · Delete = apagar.
"""
from __future__ import annotations

import argparse
import base64
import colorsys
import json
import math
import os
import random
import struct
import subprocess
import sys
import tempfile
import textwrap
import time
import traceback
import wave
import zlib
from datetime import date, datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent

# ───────────────────────── geometria (em pixels da grade do desenho; cada um vira ZOOM pixels na tela)
KEY = (255, 0, 255)                 # cor "transparente" da janela (Windows)
KEY_HEX = "#ff00ff"
APP_TITLE = "WIRED"                 # texto da barra de título (use --titulo NOTES para o original)
DEFAULT_TITLE = "NOTES"
TITLE_BOX = (58, 131, 135, 150)     # área do título no desenho (x0, y0, x1, y1), medida na arte
TITLE_DX = 76                       # de onde copiar a barra lisa para apagar o título antigo
TITLE_TARGET = (61, 134, 70, 13)    # x, y, largura, altura do texto (mesmo tamanho do NOTES)
TITLE_GREEN = "#75c43c"
HOT = {                              # retângulos dos botões (x0, y0, x1, y1)
    "min": (214, 128, 236, 150), "max": (240, 128, 261, 150), "close": (264, 128, 285, 150),
    "play": (20, 156, 55, 183), "pause": (59, 156, 90, 183), "stop": (94, 156, 127, 183),
    "arrows": (131, 156, 165, 182), "dropdown": (184, 158, 283, 182),
}
HOT_ORDER = ["close", "max", "min", "dropdown", "play", "pause", "stop", "arrows"]
SHADE_H = 185                       # altura do sticker recolhido (personagem + barra + controles)
NOTE = (20, 194, 278, 316)          # área do post-it onde ficam as tarefas
ROW_YS = [207.0, 231.5, 255.0, 278.0, 301.8]   # centro de cada linha (medido na arte; o espaçamento não é uniforme)
ROW_Y0, PITCH, VISIBLE = ROW_YS[0], 23.6, len(ROW_YS)
NOTE_Y0, NOTE_LH, NOTE_BOTTOM, NOTE_VIS = 199.0, 16.0, 316.0, 8   # anotações: linhas de texto
# fonte das anotações: nome -> famílias em ordem de preferência (a primeira instalada é usada)
NOTE_FONTS = {"Consolas": ["Consolas", "DejaVu Sans Mono", "Liberation Mono", "Courier"],
              "Segoe Print": ["Segoe Print", "Comic Sans MS", "DejaVu Sans", "Helvetica"],
              "Georgia": ["Georgia", "DejaVu Serif", "Times New Roman", "Times"]}
BOX_X, BOX_H = (27.5, 43.0), 7.75   # checkbox
BAR_X, BAR_H = (21.0, 275.0), 10.5  # barra de seleção
TEXT_X, TEXT_MAX_X = 59.3, 270.0
FOOT_X, FOOT_Y, FOOT_MAX_X = 53.0, 331.0, 252.0
DD_X, DD_Y, DD_MAX_X = 192.5, 169.5, 260.0
SCROLL_X, SCROLL_Y = (272.0, 277.0), (197.0, 314.0)
# tamanho do texto (pixels da tela por pixel da fonte, relativo ao zoom) — medido na referência
TS_TASK, TS_FOOT, TS_DD, TS_SMALL = (1.345, 1.68), (1.24, 1.56), (1.10, 1.50), (1.03, 1.30)    # (horizontal, vertical)

INK, INK_DIM = "#1b0f00", "#6b5a1c"
GREEN, GREEN_D, GREEN_HI = "#66c04a", "#2f6a2a", "#9dff7a"
BAR, CHECK, BADGE = "#e3c92b", "#2c7a24", "#7a6a12"
M_BG, M_L, M_D, M_O = "#020003", "#625f66", "#2c2c2e", "#15120f"      # menu/diálogos (cores da moldura)
B_FACE, B_L, B_D = "#434043", "#695f5e", "#2d282f"                    # botões dos diálogos
# ═════════════════════════════════════════ arte embutida (gerada a partir da referência)
SKIN_W, SKIN_H, SKIN_SEAM = 296, 356, 153      # grade de pixels; topo = linhas [0, SEAM), corpo = [SEAM, SKIN_H)
SKIN_PAL = (
    "#fcea61,#fce44d,#fce44a,#fbe44a,#fce449,#fbe449,#fce446,#fbe448,#fbe446,#fbe34e,#fce34b,#fbe34b,#fce"
    "349,#fbe34a,#fbe349,#fce348,#fbe348,#f9e756,#fae34b,#f7e658,#f1e76e,#fbe151,#fae14d,#fbe04d,#f9e04d,"
    "#fadf4d,#fce24b,#fbe24a,#fbe248,#fae24b,#fae14a,#fae146,#fbe044,#f9e146,#f5e14f,#efd655,#d6be5a,#c89"
    "887,#c39286,#75c43c,#8ea56b,#bf8f84,#978f71,#a07d75,#797470,#736365,#6f545b,#59624d,#585454,#644e5b,"
    "#534e4f,#644b59,#624b59,#624a59,#64474f,#5f4956,#5d4551,#514a50,#53424a,#484646,#443e40,#493539,#3c3"
    "338,#343233,#302d31,#35292c,#2d292d,#322426,#2f1b1d,#272d27,#29282b,#272629,#28242b,#282423,#232425,"
    "#27202a,#261f1c,#211f22,#1b1e1d,#29191b,#291818,#281817,#291717,#291618,#281814,#281616,#261616,#281"
    "614,#20191f,#231714,#1a1818,#131715,#291516,#271515,#251515,#241415,#1b151a,#1d140b,#221213,#191214,"
    "#1b0f10,#190b0b,#141216,#11110f,#120d10,#0e0d0e,#110a0b,#0c0a0c,#100708,#0b0608,#0e0303,#0a0204,#040"
    "c04,#060607,#070405,#040404,#070306,#070201,#030205,#030201,#060105,#060100,#030104,#030001,#010104,"
    "#000002,#010100,#000000"
)
# índices da paleta (0 = transparente): topo acordada + topo dormindo + corpo, zlib+base64
SKIN_DATA = (
    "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"
    "rs+ptOP3/Run9M1znv/mSv712RnU4eKyOnrKvSptXQRhOiNOc6Sn+7R3cFYZ3d8R2NF4UnlTvpp+ub0dIZ7yb1GbUYgL+bLrlPLn"
    "1Qdwuv4zTvT3e8tH+aOzMk17Vy8qjh/N1qtZd+T68/VqanfL55cuqTVKzt3n13TSd58b/i2d/u10/Pkut2Hx62d3cfcVzGtw2l7D"
    "9dvP7ue718+HxjW+dlUhSKCEj1z+Ldmbykbftx6rltVt1HSKcFymDYgo4w02UWignUTJvahApnrr3MGGU+Y9ALA6iT5eXblPBwcf"
    "+OiOjYkbn7+pXK/A6Y44vfFnLhmWNxfTWSlfIU63f8IpmtoUPrbtOX4YLmeX5zRNOYsaZ43GCEk3v4eTn7goYFRk6refMygf3PiO"
    "nW88/UBf7hiC3OdpfHd3SzBuAWm+YJxuN3nnfmaHfv4MwoBYA4/JfIV+JWXVOppl1RnNS7pY4MJi07x87WNg89erNWzbPIJIzVbz"
    "1Rr/8WBRHi56jxtOp6fbHCtf3E8/Xl26Xw4OzmrxLyTUv/zyNn6dO7+cI+/uFuCUz5/PZhevy/6sgsuVC+LU+J6T3wMll/wQBHE2"
    "S2377dvadcP2e5U3jdF4Gvn3vco5jAnjdPXxqrflxM6WOLGTv0OsgM4vn0nAWch9jtGS+YzTHUQYiuuP44zT9D5HwUYeajKbAc9s"
    "RqDwJV3gHzo8YCJmy+c2j6nYkk15rebMxz6rvevbDebVeovvOEGfLmwfnCbgVKrGBz+zxuYDcbpekT7NcsSp0p3f1bozo8w4rabj"
    "P3CKPv68h599i5BB+bn3Z29yuNSLInsvdzF2JgizDx8qt/MRGQAqxR+3nH55fZfF0+cNp/uMk12/vs04TW7q9fHn/2bfnLKVgkYW"
    "ep8DFl63F+cX5+Vt/SGBytx6ljZ/HG/JtZPtOs8c6zkz4NT8wJlQUoLT/jOnTKU+XNgR1bs1xdPi4Be66e0l4/TwcH3di4hT4U2+"
    "O5+uI0q+jFPjO05p+c3BAR7oB6gClbbGh7dvzs/RvFfe5l5X7dnE7zU+fLgdU4cPu0IeZ8sJEnX7DSc74+R8rG05oVTfMU6/3t3e"
    "QZwa1+zQD7c0Pk+78Jrn5TMI1FcUrMHLpH2jMBk0dhHqlTVmlYxSNTNPsNW3zIWNF4f77PDj042Wo6zZq8b15WSJWLiMc798oGSs"
    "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"
    "qoYaSLe4PskprXXyxtUH6ekdOgw45Wdzz17OLy0hnqdLvyH3779gE3iSfNnE/NL8EgcNSycmcOH8/PwErLhFnIUTvV3AwkePPttm"
    "4pYP45rnC88fjY2N3Vz3Yv7F0ovnID/88MP80sTY6NjEo4cE9PnzRWcjRmp8dmU1WDP1Ql5RSoofONWIU0LJdU82X9mUxpfGRpc4"
    "J/o0IQaFwUObBFlcwMUL/ddrAeU3ME7Ywi7v4uJnG4xygfOc6PvYkq0/C8+fLyz25PPP33vw4MH4+OQNefg9k2dcngOih7DlAirT"
    "7IKjUXRUT8H47s6thGpmKZ/G0MSfrhMnfBhQxjpiLhoNeRYNC1WCKC1PLqPeL91fuj85uzyONmzr6aJ9zk/pC2cXB6mMjTpQlmw0"
    "nwktX1hgp7/A5MZ6Zxq/8jNhH8GztmV24QanWWDzBGWWH+dzWDDOBPzK7CysmoM/3D0wW54cvbMcqulaPqkqpbytTxhmK+Z/ck7c"
    "VTCX4AABmQRAgNAxZtug2fGz7//8+PGkP4NEn7U/cBvDG6yczzy1LwgTx7c4iBbYUhuYLZzREy6L6JaAEa1jr0/YfnB/s7OPJ2dm"
    "QmY5j794Wcr7ksQJM5pkqvaee6bxp//ysjA5PrMs1MoKYKorMnKi+Amy1pTxnmvT4pDTwtLE8rRg6el0UmklI740caK7xLg+gRta"
    "GnJaXJoHTi3iVEdOnZGO15MEwztQzLekTtDGDTmBrgCnOuMki6hPHZ+HlZqQE2IacuKcQkaJ7I5xqgOnZDyZSpnvV1eeDDnx1n1u"
    "ajp0quOPQoE++dMjyCmdTHBOGCUN/RP6p4Xlb4QzHR8LasgScmr1c3oJQdPikBNwurs8JZzVFCWplpKRAPhxzimRMg8hMVl8+mR2"
    "GBc8XRhdmpzyxC7K+Av0jNOFzan2fnr5HuVpQ05P7yxPzmyEL5paMi2nZeTUJk4JxomlD0NMTxeA05rnDDglkyUV87s2xQWM0xRL"
    "tIaYFpbuLc2tblQt5FTP+yFvGXE4HQ459XN6suq6IE4tzZfscH2C9s7hNLQ7yIMnlxZXXDW0O7lV8CfrjFO8X5+GnJ4uPJqcnAVO"
    "l3lZ7uMUH3L6rK6yDJyMywF9op5piJ+GnGyZHR+fnAFODS1tcwI/nsan7g/9eD+nmfGxZyuuU11NJ5Odgt3eyRRn2pxeDDnNzizc"
    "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"
    "cm7pPre72fHJJWC9cXRydFI5OXFPz46PP3u2+Ay+ZOKryIuXL+H/yxf98t1339mK892PP3LN4fLjDWGbfUt306Hecflu/iVtPjsz"
    "Mzv23f3JWcZphZu77ZY9Z2ftTl6NRYMBQeo0RkyqZ2I/QvZifRrNGowA7efZ93Nzy9Pugw9RKSqFDw6F1eWZ75/NzMxMfh1ME7c9"
    "feEmi29Bbn6sZ6fEcMIemco5jfJP8DLb+KRtd3MvX/YwBd+3mqamRIPBgE+qdDqgTwOcFh1Oi3eXQAffVzwUcLmKRdfqzA8v79+f"
    "vH//6zzR60ucfmDicLoxUJf44phAev3hh0efjeTt3XLwABwAcsoSJ6BkY3p1cnZl6VpaDASCaY0wOZxyyOn50oStT4DJc3QUck2v"
    "etenVz0fTt+D+7qP/uPPwwnN6waGR3w9cbp79+63v8FpnOtTP6Zw7OyioSlJMRgMinrrcsTmhP5Jq61Pzz50OH27tDztOQ2BLq2e"
    "kk5J71dXl5deAqk/DacBu/oHOc2s2JxWOKc11/uzul5S00kxICRbHaZOI7w+LhVBn6CNm8CGHVv68Wn/oeAmTvg67T08dUMQtbS8"
    "9JX8+AtyNeS/MR7ASSSFDHCR466xHeQyyIks75FN5i4KWSaXRw8WoPEFl0Sc7HBgdW3zqNowtXQ6Ai1dMs8hOfpEnMCPj9mclqcP"
    "i6sYea1WiNO0u+Jafvq/jdPszOqr/xzg9OZ9tdUopuUIOKeQ7mBy+u+KNfJP/ZxOOCfvyvQKcDpDfZr9ypyc+LKfU1/b53C6YXe2"
    "/BonsLvZudVXR9TeMUyv3pxctPRSWo4CpbRuQkDApc79ePEU/NOCw+np8nQMOE0Dp7Pi0fv3q9PuC/fyy7nxsa/MibgMchrw4/9d"
    "TjyAh0h68t6d8Sdza68+EiceNx3ValZJlUUhGBDz9R6mETbOXsoYwuoUxJZjLCuB3Gn6ADhhTS8shsPh1RUP+KelRYiff/wq4tic"
    "k768mL/BaCCstANJpjEOL5vTPciUHoClTdyH3OY5eqbJscnHT+dW19ZAn5YpM15d3Ti6sNCFx8L+gFivj/QJcZKkrLk+PTNL8RNi"
    "Wpicmj48W+0vunlON5bnIbH5/5zTGOP07Nnk2Ci0dmuryMnWpvfVOrhwOeILBJV8p3MLp4yxCo0j57Tw4MF3S9PRU6+LFymXp6bd"
    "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"
    "RNmdBnYtOf0BbMIZLkAeyjCYnvw2qP8HnT5cIw=="
)
SPRITES = {   # nome: (x, y, largura, altura, dados zlib+base64)
    "Z_BIG": (30, 43, 13, 18,
        "eNpljk8LwjAMxfNpOuhrMsYusq1Ma6/1vqOweVF2Efz8proOwUDC++XPI0RbTJepSAoO8F/p/QFW4b7clmCMzbDqGGBmreMD"
        "2mKiiPZFz0bqEKhlNLsZG/sD8OMm11lwKv2hqty5QAfp9osBscirMESEOfvF/IPVTB+wqPs5HfNaYnY9/cUbARgaGw=="),
    "Z_SMALL": (23, 66, 12, 14,
        "eNpFjkEKgDAMBPc1FRoTLd6q1R48CX1AvQn+/w02tuJcdmDZEEDZ03nm1+CowMDivZ+os5aRyBpF/SjtEoIYnnCNEsqWjatT"
        "ZCGJzS89UrmZ5PNI/dpUyM74vZdUfdAPtlaEguYDtV0SAQ=="),
    "MARK_A": (29, 52, 12, 15,
        "eNpVzjEKgDAMBdCcJoHEBjvbgOImCO7OThW9/2YlFmqmlz8kH6CdHFXNuZgwqruQ8MuNGTHo9ToVEsv9+jyEqgG0Kx5GXzYS"
        "4eheNTBr2ptjzUOZapMgMlf3ln8tH0Y1EQ0="),
    "MARK_B": (21, 63, 14, 10,
        "eNpjYEABTk62jnCOvpqamh6cZwjkaevq6ubDeerqWtrGhoYZDAy2QHEtbS1tIHKxB0kHAZkgoK2dB+La2tjYWmsDQTHMtAId"
        "IC8HbrivV2Q0AwCdmg+o"),
    "BLINK": (82, 72, 66, 22,
        "eNrV1EEOhCAMBVBu06Rp8m/Qg3D/g0hFRkRBpKvpShf/WWhjCH9afJQrvIowu4R7nNUNxPhJkBaQCqCqegKiSgvEW3popJ61"
        "AmCvz0DPYEkGznx6zi3IrBByrhTKKO14LaD9eeDMl12AtdYAgyE9LRPJ1fhd8XwRWWuK/TCwK6bwmdiDpZRWhPx5BYZL9Uq8"
        "ruU8sfrncYU9tQEnk1Hk"),
}

# Fonte bitmap monoespaçada 6x14 (Latin-1 completo): um byte por linha de pixels.
FONT_W, FONT_H = 6, 14
FONT_DATA = (
    "eNrtVo1u0zAQDl4Uospk5hy8Eqwrk6ZtTHSUZlMlNjXv/1bYiX13zuAFENdK6dez79/+UlVr0VEqnRACCN1ms4Nz3y+gRtd3709Y"
    "L/DXw2t7+ekqWwE/PN7u2KawUus2il42hmcU3SajxVKtpwLH9a0h7ZvY01OpYM8YziF8s0730d2OdKrRW2SkFWTUbNBNTZN1JmhJ"
    "10GA0GWdquuQEfvTQCt9+KnAFzHqEuWdF/6rv+BspvAhOXTvukMGeAxRV9lf9/HH+PyQXWiNgOPIsXhrKT97OBxsjnqLYC1FhsaE"
    "765AXMHDaaR9MNczzwXOA0N1UUFctmld752zCZlZ8spxnKaJ4oRhQOcc+RvHEbgrFlDEMuvq9ykjiw4s6QxejHnfpJdZpqiBuzJa"
    "GHjUrq+/IWLOCGJKkCMbZ0jnoan11uS+dO0iXcovzLJSue/1IksttIfjm6NWneeBrlf/okL3hWo2Z886MISUQjgWujNVt2ux5Ymc"
    "5yCMIZJN7p+ufEgv971Ocfu0EkID08q4TKeyz/Iw7ff7wgMINBaRlR0MUVOd3DYIrzQ5ylgZpNrmDrLNEZy4Gq73Z2Tv4DUjOzeQ"
    "XKA477F/hnzoLNQ/RZWoqs93RZN83/v/6F9BKxbhKag79+QyxVXddvtq6PRXO4CdmEeN4SNYtCIrkTuGJg82lqcd9j/3zBa1L9Sb"
    "oYeNuDDo2Kz4L1jZP5OVc5kPvKXUnINuWpQ6xUWp21Vd5vOXTjEOw7CJUv2VjI05LDeflh6gCKbq3QbS+0R1c3P/3fsbRo9wc/tH"
    "XbynwjUceS3cnoLxVIH0INHgCm7EAs0cJnjz0vdX/umu5M3wlhL9CaZUBQr+JIuiRHEfM6UqUNwnWBRXnOrBviSeDjkIpow2mSlV"
    "gaJNRmGf5FRcMWykPL4wd3B6eYHMTYI3VYGCB8mpuFpZ8qYJRB2Gh6bV9WAT28csmPFUgWIWjGIWghtRoOhJ6oL2w3R/Knkz9i9V"
    "jZhSFWiuGrMoShT2CaZUBQr7JItigTrd4HhEzoGZcukgyFgILR0EuU+8E5UMGw+0FslOpEodZA8CpQ6yzXKlJM7lnYFOP+l+A8wo"
    "dKY="
)



# ═════════════════════════════════════════ ferramentas: fonte, PNG, imagens
_GLYPHS: dict = {}
_ALIASES = {"–": "-", "—": "-", "‘": "'", "’": "'", "“": '"', "”": '"', "\t": " ", "\n": " "}


def glyph(ch):
    if not _GLYPHS:
        raw = zlib.decompress(base64.b64decode(FONT_DATA))
        for i in range(len(raw) // FONT_H):
            _GLYPHS[chr(32 + i)] = list(raw[i * FONT_H:(i + 1) * FONT_H])
        _GLYPHS["…"] = [0] * 10 + [0b101010, 0, 0, 0]
        _GLYPHS["‖"] = [0] * 4 + [0b010100] * 7 + [0, 0, 0]
        _GLYPHS["►"] = [0] * 4 + [0b100000, 0b110000, 0b111000, 0b111100, 0b111000, 0b110000, 0b100000] + [0] * 3
        _GLYPHS["0"] = [0] * 4 + [0b011110] + [0b010010] * 5 + [0b011110] + [0] * 3     # zero sem o pontinho (não confunde com 8)
        _GLYPHS["✓"] = [0] * 5 + [0b000001, 0b000010, 0b100100, 0b011000, 0b001000] + [0] * 4
    ch = _ALIASES.get(ch, ch)
    return _GLYPHS.get(ch) or _GLYPHS["?"]


def _png(w, h, rgba):
    """Codifica RGBA 8 bits em PNG (só stdlib) — o Tk 8.6 lê PNG nativamente."""
    def chunk(tag, data):
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)
    raw = b"".join(b"\x00" + bytes(rgba[y * w * 4:(y + 1) * w * 4]) for y in range(h))
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 1)) + chunk(b"IEND", b""))


def scale_rgba(rgba, w, h, f):
    """Ampliação por vizinho mais próximo; f = fator decimal ou (fx, fy). Devolve (w2, h2, rgba)."""
    fx, fy = f if isinstance(f, tuple) else (f, f)
    w2, h2 = max(1, round(w * fx)), max(1, round(h * fy))
    if fx == 1 and fy == 1:
        return w, h, bytes(rgba)
    xs = [min(w - 1, int(x / fx)) for x in range(w2)]
    out, last_y, last_row = [], -1, b""
    for y2 in range(h2):
        ys = min(h - 1, int(y2 / fy))
        if ys != last_y:
            src = rgba[ys * w * 4:(ys + 1) * w * 4]
            px = [src[i * 4:i * 4 + 4] for i in range(w)]
            last_row, last_y = b"".join([px[x] for x in xs]), ys
        out.append(last_row)
    return w2, h2, b"".join(out)


def text_rgba(text, color, scale):
    """Texto na fonte bitmap, fundo transparente, ampliado por `scale` (decimal). Devolve (w, h, rgba)."""
    w, h = max(1, len(text)) * FONT_W, FONT_H
    ink = bytes.fromhex(color[1:]) + b"\xff"
    gl = [glyph(c) for c in text]
    rgba = bytearray(w * h * 4)
    for r in range(h):
        for ci, g in enumerate(gl):
            bits = g[r]
            if bits:
                for k in range(FONT_W):
                    if (bits >> (FONT_W - 1 - k)) & 1:
                        o = (r * w + ci * FONT_W + k) * 4
                        rgba[o:o + 4] = ink
    return scale_rgba(bytes(rgba), w, h, scale)


# ───────────────────────── arte: decodificação e composição
_SK: dict = {}


# ───────── cores do post-it
# "Amarelo" é o desenho original; as outras trocam o matiz dos amarelos (mantém brilho e cada tom).
POST_COLORS = {"Amarelo": None, "Rosa": (335, .75), "Azul": (205, .60), "Verde": (100, .55), "Lilás": (275, .55)}
DEFAULT_POST = "Amarelo"


def retint(rgb, post):
    """Devolve a cor `rgb` com o matiz do post-it escolhido, só se for um amarelo."""
    spec = POST_COLORS.get(post)
    if not spec:
        return tuple(rgb)
    h, l, s = colorsys.rgb_to_hls(*(c / 255 for c in rgb))
    if not (35 / 360 <= h <= 70 / 360 and s > .3):
        return tuple(rgb)
    r, g, b = colorsys.hls_to_rgb(spec[0] / 360, l, min(1.0, s * spec[1]))
    return round(r * 255), round(g * 255), round(b * 255)


def ui_color(hex_, post):
    return "#%02x%02x%02x" % retint(bytes.fromhex(hex_[1:]), post)


def _palette_table(post=DEFAULT_POST):
    key = "pal:" + post
    if key not in _SK:
        base = [b"\x00\x00\x00\x00"] + [bytes.fromhex(c[1:]) + b"\xff" for c in SKIN_PAL.split(",")]
        if POST_COLORS.get(post):
            base = [px if px[3] == 0 else bytes(retint(px[:3], post)) + b"\xff" for px in base]
        _SK[key] = base
    return _SK[key]


def skin_indices():
    if "idx" not in _SK:
        raw = zlib.decompress(base64.b64decode(SKIN_DATA))
        n = SKIN_SEAM * SKIN_W
        _SK["idx"] = {"awake": raw[:n] + raw[2 * n:], "sleep": raw[n:2 * n] + raw[2 * n:]}
    return _SK["idx"]


def paint_title(data, w):
    """Apaga o título original da barra (copiando a barra vizinha) e escreve APP_TITLE no mesmo tamanho."""
    x0, y0, x1, y1 = TITLE_BOX
    out = bytearray(data)
    for y in range(y0, y1):
        for x in range(x0, x1):
            d, src = (y * w + x) * 4, (y * w + x + TITLE_DX) * 4
            out[d:d + 4] = out[src:src + 4]
    # texto na fonte pixel, recortado até a tinta e esticado para a área do título original
    tw, th, t0 = text_rgba(APP_TITLE, TITLE_GREEN, 1)
    t = bytearray(t0)
    for r in range(th):
        for c in range(1, tw):
            if t0[(r * tw + c - 1) * 4 + 3] and not t0[(r * tw + c) * 4 + 3]:
                t[(r * tw + c) * 4:(r * tw + c) * 4 + 4] = t0[(r * tw + c - 1) * 4:(r * tw + c - 1) * 4 + 4]
    ink = [(r, c) for r in range(th) for c in range(tw) if t[(r * tw + c) * 4 + 3]]
    if not ink:
        return bytes(out)
    r0, r1 = min(r for r, _ in ink), max(r for r, _ in ink) + 1
    c0, c1 = min(c for _, c in ink), max(c for _, c in ink) + 1
    iw, ih = c1 - c0, r1 - r0
    crop = b"".join(t[((r * tw) + c0) * 4:((r * tw) + c1) * 4] for r in range(r0, r1))
    tx, ty, tw2, th2 = TITLE_TARGET
    sw, sh, sc = scale_rgba(crop, iw, ih, (tw2 / iw, th2 / ih))
    for r in range(sh):
        for c in range(sw):
            so, do = (r * sw + c) * 4, ((ty + r) * w + tx + c) * 4
            if sc[so + 3]:
                out[do:do + 4] = sc[so:so + 4]
    return bytes(out)


def skin_rgba(char, rows=None, post=DEFAULT_POST):
    """RGBA (1x, grade do desenho) do personagem 'sleep' ou 'awake'; `rows` limita a altura."""
    idx = skin_indices()[char]
    if rows:
        idx = idx[:rows * SKIN_W]
    t = _palette_table(post)
    data = b"".join([t[i] for i in idx])
    return data if APP_TITLE == DEFAULT_TITLE else paint_title(data, SKIN_W)


def sprite_rgba(name):
    x, y, w, h, data = SPRITES[name]
    idx = zlib.decompress(base64.b64decode(data))
    t = _palette_table()
    return x, y, w, h, b"".join([t[i] for i in idx])


def crop_rgba(rgba, w, x0, y0, x1, y1):
    return b"".join([rgba[(y * w + x0) * 4:(y * w + x1) * 4] for y in range(y0, y1)]), x1 - x0, y1 - y0


def _shade(px, k, add=0):
    return bytes((min(255, int(px[0] * k + add)), min(255, int(px[1] * k + add)), min(255, int(px[2] * k + add)), px[3]))


def button_down(rgba, w, h):
    """Botão afundado: conteúdo desce 1 px na grade, escurece e ganha sombra na borda de cima/esquerda."""
    px = [rgba[i * 4:i * 4 + 4] for i in range(w * h)]
    edge = b"\x15\x12\x0f\xff"
    out = []
    for y in range(h):
        for x in range(w):
            p = px[(y - 1) * w + (x - 1)] if x > 0 and y > 0 else px[y * w + x]
            if (x == 0 or y == 0) and px[y * w + x][3]:
                out.append(edge)
            else:
                out.append(_shade(p, 0.78) if p[3] else p)
    return b"".join(out)


def button_hover(rgba, w, h):
    px = [rgba[i * 4:i * 4 + 4] for i in range(w * h)]
    return b"".join([_shade(p, 1.16, 8) if p[3] else p for p in px])


# ═════════════════════════════════════════ sons (sintetizados; nenhum arquivo externo)
import math
RATE = 22050
SOUND_DEFS = {   # nome: [(tipo, frequência/None, ms, volume)]
    "click": [("noise", None, 6, .30), ("square", 1500, 14, .30)],
    "tick": [("square", 2300, 9, .22)],
    "check": [("square", 1320, 28, .26), ("square", 1760, 40, .26)],
    "uncheck": [("square", 990, 28, .24), ("square", 740, 40, .24)],
    "start": [("square", 660, 55, .28), ("square", 990, 55, .28), ("square", 1320, 90, .28)],
    "pause": [("square", 880, 55, .26), ("square", 660, 90, .26)],
    "stop": [("square", 880, 50, .26), ("square", 520, 50, .26), ("square", 330, 110, .26)],
    "wake": [("tri", 523, 80, .34), ("tri", 659, 80, .34), ("tri", 784, 80, .34), ("tri", 1047, 170, .34)],
    "sleep": [("tri", 784, 110, .26), ("tri", 659, 110, .26), ("tri", 523, 260, .26)],
    "done": [("tri", 988, 120, .38), ("tri", 988, 90, .0), ("tri", 988, 120, .38), ("tri", 1319, 330, .38)],
    "open": [("square", 1100, 14, .2), ("square", 1650, 18, .2)],
    "error": [("square", 200, 140, .3)],
}


# ───────── pacotes de som (escolha no menu ▼ → Som >)
SOUND_PACKS = {
    "Suave": {
        "click": [("sine", 880, 30, .10)], "tick": [("sine", 1100, 25, .08)],
        "check": [("sine", 660, 120, .12), ("sine", 880, 160, .12)],
        "uncheck": [("sine", 740, 100, .12), ("sine", 554, 140, .12)],
        "start": [("sine", 0, 150, 0), ("sine", 0, 150, 0), ("sine", 0, 150, 0), ("sine", 587.3, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 493.9, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 659.3, 225, 0.12)],
        "pause": [("sine", 740.0, 225, 0.12), ("sine", 493.9, 600, 0.12), ("sine", 440.0, 600, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 493.9, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 659.3, 225, 0.12)],
        "stop": [("sine", 523, 150, .12), ("sine", 392, 260, .12)],
        "wake": [("sine", 392, 150, .12), ("sine", 523, 150, .12), ("sine", 659, 150, .12), ("sine", 784, 300, .12)],
        "sleep": [("sine", 659, 150, .12), ("sine", 523, 150, .12), ("sine", 392, 350, .12)],
        "done": [("sine", 740.0, 225, 0.12), ("sine", 493.9, 600, 0.12), ("sine", 440.0, 600, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 493.9, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 659.3, 225, 0.12)],
        "open": [("sine", 880, 60, .08), ("sine", 1100, 80, .08)],
        "error": [("sine", 330, 220, .12)],
        "break": [("sine", 659, 150, .13), ("sine", 880, 250, .13)],
    },
    "Cristal": {
        "click": [("sine", 2400, 40, .08)], "tick": [("sine", 2800, 30, .06)],
        "check": [("sine", 1568, 200, .10), ("sine", 2093, 260, .10)],
        "uncheck": [("sine", 1047, 200, .10), ("sine", 784, 260, .10)],
        "start": [("sine", 0, 150, 0), ("sine", 0, 150, 0), ("sine", 0, 150, 0), ("sine", 1174.7, 150, 0.1), ("sine", 1108.7, 150, 0.1), ("sine", 987.8, 150, 0.1), ("sine", 1108.7, 150, 0.1), ("sine", 1174.7, 150, 0.1), ("sine", 1318.5, 225, 0.1)],
        "pause": [("sine", 1480.0, 225, 0.1), ("sine", 987.8, 600, 0.1), ("sine", 880.0, 600, 0.1), ("sine", 1174.7, 150, 0.1), ("sine", 1108.7, 150, 0.1), ("sine", 987.8, 150, 0.1), ("sine", 1108.7, 150, 0.1), ("sine", 1174.7, 150, 0.1), ("sine", 1318.5, 225, 0.1)],
        "stop": [("sine", 1047, 120, .10), ("sine", 784, 120, .10), ("sine", 523, 260, .10)],
        "wake": [("sine", 1047, 110, .10), ("sine", 1319, 110, .10), ("sine", 1568, 110, .10), ("sine", 2093, 300, .10)],
        "sleep": [("sine", 2093, 110, .10), ("sine", 1568, 110, .10), ("sine", 1047, 300, .10)],
        "done": [("sine", 1480.0, 225, 0.1), ("sine", 987.8, 600, 0.1), ("sine", 880.0, 600, 0.1), ("sine", 1174.7, 150, 0.1), ("sine", 1108.7, 150, 0.1), ("sine", 987.8, 150, 0.1), ("sine", 1108.7, 150, 0.1), ("sine", 1174.7, 150, 0.1), ("sine", 1318.5, 225, 0.1)],
        "open": [("sine", 2093, 60, .08), ("sine", 2637, 80, .08)],
        "error": [("sine", 311, 260, .12)],
        "break": [("sine", 2093, 150, .10), ("sine", 1568, 250, .10)],
    },
    "Harpa": {
        "click": [("harp", 660, 40, .10)], "tick": [("harp", 880, 30, .08)],
        "check": [("harp", 523, 180, .12), ("harp", 659, 180, .12), ("harp", 784, 220, .12)],
        "uncheck": [("harp", 784, 180, .12), ("harp", 659, 180, .12), ("harp", 523, 220, .12)],
        "start": [("harp", 0, 150, 0), ("harp", 0, 150, 0), ("harp", 0, 150, 0), ("harp", 587.3, 150, 0.12), ("harp", 554.4, 150, 0.12), ("harp", 493.9, 150, 0.12), ("harp", 554.4, 150, 0.12), ("harp", 587.3, 150, 0.12), ("harp", 659.3, 225, 0.12)],
        "pause": [("harp", 740.0, 225, 0.12), ("harp", 493.9, 600, 0.12), ("harp", 440.0, 600, 0.12), ("harp", 587.3, 150, 0.12), ("harp", 554.4, 150, 0.12), ("harp", 493.9, 150, 0.12), ("harp", 554.4, 150, 0.12), ("harp", 587.3, 150, 0.12), ("harp", 659.3, 225, 0.12)],
        "stop": [("harp", 392, 200, .12), ("harp", 330, 200, .12), ("harp", 262, 320, .12)],
        "wake": [("harp", 392, 150, .12), ("harp", 523, 150, .12), ("harp", 659, 150, .12), ("harp", 784, 340, .12)],
        "sleep": [("harp", 659, 150, .12), ("harp", 523, 150, .12), ("harp", 392, 360, .12)],
        "done": [("harp", 740.0, 225, 0.12), ("harp", 493.9, 600, 0.12), ("harp", 440.0, 600, 0.12), ("harp", 587.3, 150, 0.12), ("harp", 554.4, 150, 0.12), ("harp", 493.9, 150, 0.12), ("harp", 554.4, 150, 0.12), ("harp", 587.3, 150, 0.12), ("harp", 659.3, 225, 0.12)],
        "open": [("harp", 784, 80, .09), ("harp", 988, 90, .09)],
        "error": [("harp", 220, 260, .12)],
        "break": [("harp", 784, 160, .12), ("harp", 523, 280, .12)],
    },
    "Grave": {
        "click": [("sine", 220, 40, .10)], "tick": [("sine", 330, 30, .08)],
        "check": [("sine", 262, 180, .12), ("sine", 330, 200, .12)],
        "uncheck": [("sine", 330, 180, .12), ("sine", 262, 200, .12)],
        "start": [("sine", 0, 150, 0), ("sine", 0, 150, 0), ("sine", 0, 150, 0), ("sine", 587.3, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 493.9, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 659.3, 225, 0.12)],
        "pause": [("sine", 740.0, 225, 0.12), ("sine", 493.9, 600, 0.12), ("sine", 440.0, 600, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 493.9, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 659.3, 225, 0.12)],
        "stop": [("sine", 247, 200, .12), ("sine", 196, 200, .12), ("sine", 147, 340, .12)],
        "wake": [("sine", 196, 160, .12), ("sine", 247, 160, .12), ("sine", 294, 160, .12), ("sine", 392, 360, .12)],
        "sleep": [("sine", 294, 160, .12), ("sine", 247, 160, .12), ("sine", 196, 360, .12)],
        "done": [("sine", 740.0, 225, 0.12), ("sine", 493.9, 600, 0.12), ("sine", 440.0, 600, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 493.9, 150, 0.12), ("sine", 554.4, 150, 0.12), ("sine", 587.3, 150, 0.12), ("sine", 659.3, 225, 0.12)],
        "open": [("sine", 330, 70, .09), ("sine", 392, 90, .09)],
        "error": [("sine", 147, 280, .12)],
        "break": [("sine", 330, 160, .12), ("sine", 262, 300, .12)],
    },
}


def synth(segments):
    out = []
    rnd = random.Random(7)
    for kind, freq, ms, vol in segments:
        n = int(RATE * ms / 1000)
        for i in range(n):
            env = 1.0 - i / n
            if kind in ("sine", "harp"):
                t = i / RATE
                s = math.sin(2 * math.pi * freq * t)
                if kind == "harp":
                    s = (s + .3 * math.sin(4 * math.pi * freq * t)) / 1.3
                env = min(1.0, i / (.012 * RATE)) * (1 - i / n) ** 2
            elif kind == "noise":
                s = rnd.uniform(-1, 1)
            elif kind == "square":
                s = 1.0 if (i * freq / RATE) % 1.0 < .5 else -1.0
            else:   # triângulo
                ph = (i * freq / RATE) % 1.0
                s = 4 * abs(ph - .5) - 1
            out.append(int(32767 * vol * env * s))
    return out


def write_wav(path, samples):
    with wave.open(str(path), "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(RATE)
        w.writeframes(struct.pack("<%dh" % len(samples), *samples))


class Sounds:
    """Gera os .wav do pacote escolhido numa pasta temporária (uma vez) e toca sem travar a interface."""

    def __init__(self, enabled=True, pack="Grave"):
        self.enabled = enabled
        self.ok = True
        self.set_pack(pack)

    def set_pack(self, pack):
        if pack not in SOUND_PACKS:
            pack = "Grave"
        self.pack = pack
        self.dir = Path(tempfile.gettempdir()) / "NotesSticker_snd_v7" / str(list(SOUND_PACKS).index(pack))
        try:
            self.dir.mkdir(parents=True, exist_ok=True)
            for name, seg in SOUND_PACKS[pack].items():
                f = self.dir / f"{name}.wav"
                if not f.exists():
                    write_wav(f, synth(seg))
            self.ok = True
        except Exception:
            self.ok = False

    def play(self, name):
        if not (self.enabled and self.ok):
            return
        f = str(self.dir / f"{name}.wav")
        try:
            if sys.platform == "win32":
                import winsound
                winsound.PlaySound(f, winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT)
            else:
                cmd = ["afplay", f] if sys.platform == "darwin" else ["paplay", f]
                subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        except Exception:
            pass


# ═════════════════════════════════════════ editor de linha (para tarefas e diálogos)
class LineEdit:
    def __init__(self, text="", maxlen=120):
        self.text, self.pos, self.maxlen, self.off = text, len(text), maxlen, 0
        self.anchor, self.undo = None, []

    def insert(self, s):
        s = "".join(c for c in s if c.isprintable())[:max(0, self.maxlen - len(self.text))]
        self.text = self.text[:self.pos] + s + self.text[self.pos:]
        self.pos += len(s)

    def sel(self):
        if self.anchor is None or self.anchor == self.pos:
            return None
        return (min(self.anchor, self.pos), max(self.anchor, self.pos))

    def key(self, keysym, char="", ctrl=False, paste="", shift=False, copy=None):
        """Processa uma tecla. Devolve 'enter', 'escape' ou None."""
        if keysym in ("Return", "KP_Enter"):
            return "enter"
        if keysym == "Escape":
            return "escape"
        lk = keysym.lower()
        n = len(self.text)
        pos = max(0, min(self.pos, n))
        anc = max(0, min(self.anchor if self.anchor is not None else pos, n))
        lo, hi = min(anc, pos), max(anc, pos)

        def replace(a, b, new):
            new = "".join(c for c in new if c.isprintable())
            new = new[:max(0, self.maxlen - (len(self.text) - (b - a)))]
            self.undo.append((self.text, self.pos))
            del self.undo[:-200]
            self.text = self.text[:a] + new + self.text[b:]
            self.pos = a + len(new)
            self.anchor = None

        if ctrl and lk == "a":
            self.anchor, self.pos = 0, n
        elif ctrl and lk in ("c", "x"):
            if hi > lo and copy:
                copy(self.text[lo:hi])
            if lk == "x" and hi > lo:
                replace(lo, hi, "")
        elif ctrl and lk == "z":
            if self.undo:
                self.text, self.pos = self.undo.pop()
                self.anchor = None
        elif (ctrl and lk == "v") or char == "\x16":
            replace(lo, hi, paste.replace("\r", " ").replace("\n", " "))
        elif keysym in ("Left", "Right", "Home", "End"):
            if keysym == "Left":
                np = _word_left(self.text, pos) if ctrl else max(0, pos - 1)
            elif keysym == "Right":
                np = _word_right(self.text, pos) if ctrl else min(n, pos + 1)
            elif keysym == "Home":
                np = 0
            else:
                np = n
            if shift:
                self.anchor = anc
            else:
                self.anchor = None
                if hi > lo and not ctrl and keysym in ("Left", "Right"):
                    np = lo if keysym == "Left" else hi
            self.pos = np
        elif keysym == "BackSpace":
            if hi > lo:
                replace(lo, hi, "")
            elif pos:
                replace(_word_left(self.text, pos) if ctrl else pos - 1, pos, "")
        elif keysym == "Delete":
            if hi > lo:
                replace(lo, hi, "")
            elif pos < n:
                replace(pos, pos + 1, "")
        elif char and char.isprintable():         # (AltGr chega como Ctrl+Alt no Windows: por isso não filtramos ctrl)
            replace(lo, hi, char)
        return None
    def view(self, maxchars):
        """(trecho visível, posição do cursor dentro do trecho)."""
        maxchars = max(2, maxchars)
        if self.pos < self.off:
            self.off = self.pos
        if self.pos > self.off + maxchars - 1:
            self.off = self.pos - maxchars + 1
        self.off = max(0, min(self.off, max(0, len(self.text) - maxchars + 1)))
        return self.text[self.off:self.off + maxchars], self.pos - self.off

# ═════════════════════════════════════════ dados (sem interface → testável)
def default_data_path() -> Path:
    base = os.environ.get("APPDATA") or str(Path.home() / ".config")
    return Path(base) / "NotesSticker" / "data.json"


def _task(text: str, done: bool = False) -> dict:
    return {"text": text, "done": done, "pomos": 0}


class Store:
    """Listas de tarefas + estado salvo em JSON."""

    def __init__(self, path):
        self.path = Path(path)
        self.data = self._load()

    # --- persistência
    def _default(self) -> dict:
        return {
            "lists": {
                "To-Do List": [
                    _task("Estudar para a prova", True),
                    _task("Responder e-mails"),
                    _task("Organizar o quarto"),
                    _task("Fazer exercícios"),
                    _task("Planejar a semana"),
                ]
            },
            "current": "To-Do List",
            "sel": 0,
            "pos": None,
            "today": {"date": str(date.today()), "count": 0},
        }

    def _load(self) -> dict:
        try:
            d = json.loads(self.path.read_text(encoding="utf-8"))
            assert isinstance(d["lists"], dict) and d["lists"]
            for name, items in d["lists"].items():
                assert isinstance(items, list)
                for t in items:
                    t.setdefault("pomos", 0)
                    t.setdefault("done", False)
                    t["text"] = str(t.get("text", ""))
            if d.get("current") not in d["lists"]:
                d["current"] = next(iter(d["lists"]))
            d.setdefault("sel", 0)
            d.setdefault("notas", [])
            d.setdefault("pos", None)
            d.setdefault("today", {"date": str(date.today()), "count": 0})
            return d
        except FileNotFoundError:
            return self._default()
        except Exception:
            try:  # arquivo corrompido: guarda cópia e recomeça
                self.path.replace(self.path.with_suffix(".bak"))
            except OSError:
                pass
            return self._default()

    def save(self) -> None:
        try:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps(self.data, ensure_ascii=False, indent=2), encoding="utf-8")
            os.replace(tmp, self.path)
        except OSError as e:
            print(f"[aviso] não consegui salvar: {e}", file=sys.stderr)

    # --- listas
    @property
    def current(self) -> str:
        return self.data["current"]

    @property
    def tasks(self) -> list:
        return self.data["lists"][self.current]

    # --- anotações: listas de um único bloco de texto, sem checklist
    def is_note(self, name=None) -> bool:
        return (name or self.current) in self.data.get("notas", [])

    def new_note(self, name: str) -> bool:
        if not self.new_list(name):
            return False
        self.data.setdefault("notas", []).append(self.current)
        self.tasks.append(_task(""))
        self.data["sel"] = 0
        return True

    def list_names(self) -> list:
        return list(self.data["lists"])

    @property
    def sel(self) -> int:
        n = len(self.tasks)
        self.data["sel"] = max(0, min(self.data.get("sel", 0), max(0, n - 1)))
        return self.data["sel"]

    @sel.setter
    def sel(self, v: int) -> None:
        self.data["sel"] = v

    def switch(self, name: str) -> None:
        if name in self.data["lists"]:
            self.data["current"] = name
            self.data["sel"] = 0

    def new_list(self, name: str) -> bool:
        name = name.strip()
        if not name or name in self.data["lists"]:
            return False
        self.data["lists"][name] = []
        self.switch(name)
        return True

    def rename_list(self, new: str) -> bool:
        new = new.strip()
        if not new or (new in self.data["lists"] and new != self.current):
            return False
        old = self.current
        self.data["lists"] = {(new if k == old else k): v for k, v in self.data["lists"].items()}
        self.data["current"] = new
        self.data["notas"] = [new if n == old else n for n in self.data.get("notas", [])]
        return True

    def delete_list(self) -> bool:
        if len(self.data["lists"]) <= 1:
            return False
        self.data["notas"] = [n for n in self.data.get("notas", []) if n != self.current]
        del self.data["lists"][self.current]
        self.data["current"] = next(iter(self.data["lists"]))
        self.data["sel"] = 0
        return True

    # --- tarefas
    def add(self, text: str = "") -> int:
        self.tasks.append(_task(text))
        self.data["sel"] = len(self.tasks) - 1
        return self.data["sel"]

    def remove(self, i: int) -> None:
        if 0 <= i < len(self.tasks):
            del self.tasks[i]

    def toggle(self, i: int) -> None:
        if 0 <= i < len(self.tasks):
            self.tasks[i]["done"] = not self.tasks[i]["done"]

    def set_text(self, i: int, text: str) -> None:
        if 0 <= i < len(self.tasks):
            self.tasks[i]["text"] = text

    def move(self, i: int, d: int) -> int:
        j = i + d
        if 0 <= i < len(self.tasks) and 0 <= j < len(self.tasks):
            self.tasks[i], self.tasks[j] = self.tasks[j], self.tasks[i]
            self.data["sel"] = j
            return j
        return i

    def clear_done(self) -> int:
        before = len(self.tasks)
        self.data["lists"][self.current] = [t for t in self.tasks if not t["done"]]
        return before - len(self.tasks)

    # --- contagem do dia
    def today_count(self) -> int:
        t = self.data["today"]
        if t.get("date") != str(date.today()):
            t["date"], t["count"] = str(date.today()), 0
        return t["count"]

    def add_pomo(self, task: dict | None) -> None:
        self.today_count()
        self.data["today"]["count"] += 1
        if task is not None and any(task is t for t in self.tasks):
            task["pomos"] = task.get("pomos", 0) + 1


class Pomodoro:
    """Máquina de estados do timer: foco → pausa (curta, ou longa a cada N)."""

    IDLE, RUNNING, PAUSED = "idle", "running", "paused"
    LABELS = {"focus": "Foco", "short": "Pausa", "long": "Pausa longa"}

    def __init__(self, focus, short, long_, every=4, clock=time.monotonic):
        self.focus, self.short, self.long, self.every = focus, short, long_, max(1, every)
        self.clock = clock
        self.state = self.IDLE
        self.phase = "focus"
        self.remaining = float(focus)
        self.cycles = 0
        self._end = 0.0

    def duration(self, phase=None) -> float:
        return {"focus": self.focus, "short": self.short, "long": self.long}[phase or self.phase]

    def start(self) -> None:
        if self.state == self.RUNNING:
            return
        if self.state == self.IDLE:
            self.remaining = float(self.duration())
        self._end = self.clock() + self.remaining
        self.state = self.RUNNING

    def pause(self) -> None:
        if self.state == self.RUNNING:
            self.remaining = max(0.0, self._end - self.clock())
            self.state = self.PAUSED

    def stop(self) -> None:
        self.state, self.phase = self.IDLE, "focus"
        self.remaining = float(self.focus)

    def left(self) -> float:
        if self.state == self.RUNNING:
            return max(0.0, self._end - self.clock())
        return self.remaining

    def tick(self):
        """Chame periodicamente. Devolve 'focus_done', 'break_done' ou None."""
        if self.state != self.RUNNING:
            return None
        self.remaining = self._end - self.clock()
        if self.remaining > 0:
            return None
        if self.phase == "focus":
            self.cycles += 1
            self.phase = "long" if self.cycles % self.every == 0 else "short"
            self.remaining = float(self.duration())
            self._end = self.clock() + self.remaining   # a pausa começa sozinha
            return "focus_done"
        self.phase, self.state = "focus", self.IDLE
        self.remaining = float(self.focus)
        return "break_done"

    def label(self) -> str:
        return self.LABELS[self.phase]

    def mmss(self) -> str:
        s = max(0, math.ceil(self.left()))
        return f"{s // 60:02d}:{s % 60:02d}"

# ═════════════════════════════════════════ início automático com o Windows
def startup_file() -> Path:
    base = os.environ.get("APPDATA") or str(Path.home())
    return Path(base) / "Microsoft" / "Windows" / "Start Menu" / "Programs" / "Startup" / "NOTES_sticker.vbs"


def autostart_enabled() -> bool:
    return startup_file().exists()


def autostart_script(exe, script) -> str:
    """VBScript que abre o programa sem janela de console (aspas dobradas = aspas literais no VBS)."""
    return f'CreateObject("WScript.Shell").Run """{exe}"" ""{script}""", 0, False\r\n'


def set_autostart(on: bool) -> None:
    f = startup_file()
    if not on:
        f.unlink(missing_ok=True)
        return
    exe = Path(sys.executable)
    pyw = exe.with_name("pythonw.exe")
    if pyw.exists():
        exe = pyw
    f.parent.mkdir(parents=True, exist_ok=True)
    enc = "mbcs" if sys.platform == "win32" else "utf-8"       # o WScript lê no código de página do Windows
    f.write_bytes(autostart_script(exe, Path(__file__).resolve()).encode(enc, errors="replace"))

LOG = HERE / "notes_sticker_erro.log"


def log_error(text):
    try:
        with open(LOG, "a", encoding="utf-8") as f:
            f.write(f"--- {datetime.now():%Y-%m-%d %H:%M:%S} ---\n{text}\n")
    except OSError:
        pass


def show_error(text):
    log_error(text)
    try:
        import tkinter as tk
        from tkinter import messagebox
        r = tk.Tk()
        r.withdraw()
        messagebox.showerror("NOTES — erro", text[-1500:] + f"\n(salvo em {LOG.name})")
        r.destroy()
    except Exception:
        print(text, file=sys.stderr)

# ═════════════════════════════════════════ interface
def _word_left(t, p):
    while p > 0 and t[p - 1].isspace():
        p -= 1
    while p > 0 and not t[p - 1].isspace():
        p -= 1
    return p


def _word_right(t, p):
    n = len(t)
    while p < n and not t[p].isspace():
        p += 1
    while p < n and t[p].isspace():
        p += 1
    return p


class NotesApp:
    def __init__(self, root, store: Store, pomo: Pomodoro, zoom: float, sounds: Sounds):
        import tkinter as tk
        self.tk = tk
        self.root, self.store, self.pomo, self.snd = root, store, pomo, sounds
        z = self.z = float(zoom)
        sc = lambda t: (t[0] * z, t[1] * z)
        self.ts_task, self.ts_foot, self.ts_dd, self.ts_small = sc(TS_TASK), sc(TS_FOOT), sc(TS_DD), sc(TS_SMALL)
        self.W, self.H, self.Hs = round(SKIN_W * z), round(SKIN_H * z), round(SHADE_H * z)
        self.char = "sleep"
        self.post = store.data.get("cor", DEFAULT_POST)
        self.post = self.post if self.post in POST_COLORS else DEFAULT_POST
        self.pc = self.post_palette()
        from tkinter import font as tkfont
        self.tkfont = tkfont
        fams = set(tkfont.families(root))
        self.ui_family = next((f for f in ("Consolas", "Cascadia Mono", "Courier New", "DejaVu Sans Mono",
                                           "Liberation Mono") if f in fams), "Courier")
        self.f_task = tkfont.Font(root, family=self.ui_family, size=-round(13 * z))
        self.f_foot = tkfont.Font(root, family=self.ui_family, size=-round(12 * z))
        self.f_ui = tkfont.Font(root, family=("Fixedsys" if "Fixedsys" in fams else "Courier"),
                                size=-round(11 * z))
        self.note_font_name = store.data.get("fonte_nota", "Consolas")
        if self.note_font_name not in NOTE_FONTS:
            self.note_font_name = "Consolas"
        self.f_note = self.make_note_font(self.note_font_name)
        self.f_task = self.f_note       # a mesma fonte vale para anotações e listas
        self.note_editing, self.note_pos = False, 0
        self.note_anchor, self.note_undo = None, []
        self.note_follow, self._nl_key, self._nl_val = False, None, None
        self.note_dragging = False
        self.edit_dragging = False
        self.shaded, self.pinned = False, True
        self.scroll = 0
        self.hover = self.pressed = None
        self.drag = None
        self.swallow = False
        self.edit = self.menu = self.modal = None
        self.flash_text, self.flash_until = "", 0.0
        self.focus_task = None
        self.t0 = time.time()
        self.next_blink, self.blink_until = self.t0 + 3.0, 0.0
        self.last_slow = 0.0
        self._img_cache, self._btn_cache, self._base, self._skin = {}, {}, {}, {}
        self._fx = {}

        root.title(APP_TITLE)
        root.overrideredirect(True)
        root.attributes("-topmost", True)
        root.after(150, self.show_in_taskbar)
        self.transparent = True
        try:
            root.attributes("-transparentcolor", KEY_HEX)
        except tk.TclError:
            self.transparent = False
        bg_hex = KEY_HEX if self.transparent else "#000000"
        root.configure(bg=bg_hex)
        self.canvas = tk.Canvas(root, width=self.W, height=self.H, bg=bg_hex, bd=0, highlightthickness=0)
        self.canvas.pack()
        self.bg = self.canvas.create_image(0, 0, anchor="nw", image=self.skin_photo("sleep", False), tags="bg")
        self._build_fx()
        self._place_window()
        self._bind()
        self.draw()
        root.after(250, lambda: self.skin_photo("awake", False))      # prepara o outro estado
        root.after(50, self.tick)

    # ───────── imagens
    def photo(self, w, h, rgba):
        return self.tk.PhotoImage(master=self.root, data=base64.b64encode(_png(w, h, rgba)).decode("ascii"),
                                  format="png")

    def base_rgba(self, char):
        if char not in self._base:
            self._base[char] = skin_rgba(char, post=self.post)
        return self._base[char]

    def skin_photo(self, char, shaded):
        key = (char, shaded)
        if key not in self._skin:
            rows = SHADE_H if shaded else SKIN_H
            w, h, rgba = scale_rgba(self.base_rgba(char)[:rows * SKIN_W * 4], SKIN_W, rows, self.z)
            self._skin[key] = self.photo(w, h, rgba)
        return self._skin[key]

    def text_photo(self, text, color, ts):
        key = (text, color, round(ts[0], 3), round(ts[1], 3))
        img = self._img_cache.get(key)
        if img is None:
            w, h, rgba = text_rgba(text, color, ts)
            img = self._img_cache[key] = self.photo(w, h, rgba)
        return img

    # ───────── coordenadas
    def cx(self, v):
        return v * self.z

    def cy(self, v):
        return v * self.z

    def to_grid(self, x, y):
        return x / self.z, y / self.z

    @staticmethod
    def inside(r, x, y):
        return r[0] <= x <= r[2] and r[1] <= y <= r[3]

    # ───────── texto bitmap
    def tw(self, text, ts):
        """Largura do texto em unidades da grade."""
        return len(text) * FONT_W * ts[0] / self.z

    def fit(self, text, maxw, ts):
        n = int(maxw * self.z // (FONT_W * ts[0]))
        if len(text) <= n:
            return text
        return text[:n - 1].rstrip() + "…" if n > 0 else ""

    def put_text(self, x, yc, text, color, ts, tags, anchor="w"):
        """Escreve `text` com centro vertical em yc. Devolve a largura em unidades da grade."""
        if not text:
            return 0.0
        img = self.text_photo(text, color, ts)
        wpx = max(1, round(len(text) * FONT_W * ts[0]))
        x0 = self.cx(x) - (wpx if anchor == "e" else 0)
        self.canvas.create_image(x0, self.cy(yc) - 7.5 * ts[1], anchor="nw", image=img, tags=tags)
        return wpx / self.z

    def rect(self, x0, y0, x1, y1, fill="", outline="", width=1, tags=None):
        return self.canvas.create_rectangle(self.cx(x0), self.cy(y0), self.cx(x1), self.cy(y1),
                                            fill=fill, outline=outline, width=width, tags=tags)

    # ───────── janela
    def _place_window(self):
        sw, sh = self.root.winfo_screenwidth(), self.root.winfo_screenheight()
        pos = self.store.data.get("pos")
        if pos and 0 <= pos[0] < sw - 80 and 0 <= pos[1] < sh - 80:
            x, y = pos
        else:
            x, y = max(0, sw - self.W - 40), 30
        self.root.geometry(f"{self.W}x{self.H}+{x}+{y}")

    def _bind(self):
        c, r = self.canvas, self.root
        c.bind("<Button-1>", self.on_press)
        c.bind("<Double-Button-1>", self.on_double)
        c.bind("<B1-Motion>", self.on_drag)
        c.bind("<ButtonRelease-1>", self.on_release)
        c.bind("<Motion>", self.on_motion)
        c.bind("<Leave>", lambda e: self._set_hover(None))
        c.bind("<Button-3>", self.on_context)
        c.bind("<Button-2>", self.on_context)
        c.bind("<MouseWheel>", self.on_wheel)
        c.bind("<Button-4>", self.on_wheel)
        c.bind("<Button-5>", self.on_wheel)
        r.bind("<Key>", self.on_key)

    # ───────── personagem e efeitos
    def _build_fx(self):
        cv = self.canvas
        for name in ("Z_BIG", "Z_SMALL", "MARK_A", "MARK_B", "BLINK"):
            x, y, w, h, rgba = sprite_rgba(name)
            w2, h2, sc = scale_rgba(rgba, w, h, self.z)
            img = self.photo(w2, h2, sc)
            item = cv.create_image(self.cx(x), self.cy(y), anchor="nw", image=img, state="hidden", tags="fx")
            self._fx[name] = dict(item=item, img=img, x=x, y=y, shown=False, pos=(x, y))

    def fx_set(self, name, dx, dy, visible):
        f = self._fx[name]
        pos = (f["x"] + dx, f["y"] + dy)
        if pos != f["pos"]:
            self.canvas.coords(f["item"], self.cx(pos[0]), self.cy(pos[1]))
            f["pos"] = pos
        if visible != f["shown"]:
            self.canvas.itemconfig(f["item"], state="normal" if visible else "hidden")
            f["shown"] = visible

    def update_fx(self, now):
        asleep = self.char == "sleep"
        ph = (now - self.t0) % 3.4
        self.fx_set("Z_SMALL", 0, -5 * min(1.0, ph / 2.3), asleep and ph < 2.3)
        self.fx_set("Z_BIG", 0, -6 * min(1.0, max(0.0, ph - 0.9) / 2.3), asleep and 0.9 <= ph < 3.2)
        jit = 1 if int(now * 2.6) % 2 else 0                          # traços de "atenção" tremem
        self.fx_set("MARK_A", jit * .6, -jit * .6, not asleep)
        self.fx_set("MARK_B", -jit * .6, jit * .6, not asleep)
        if not asleep and now >= self.next_blink:                     # piscar
            self.blink_until = now + 0.16
            self.next_blink = now + random.uniform(2.5, 6.0)
        self.fx_set("BLINK", 0, 0, (not asleep) and now < self.blink_until)

    def want_char(self):
        return "awake" if (self.pomo.state == Pomodoro.RUNNING and self.pomo.phase == "focus") else "sleep"

    def sync_char(self, quiet=False):
        want = self.want_char()
        if want != self.char:
            self.char = want
            self.canvas.itemconfig(self.bg, image=self.skin_photo(want, self.shaded))
            self.next_blink = time.time() + 2.0
            if not quiet:   # o som do próprio evento já toca; este não pode cortá-lo
                self.snd.play("wake" if want == "awake" else "sleep")
            self.update_fx(time.time())                  # esconde/mostra Zs e tracinhos já neste quadro
            self.draw_btn()

    # ───────── botões (apertar / passar o mouse / brilho)
    def btn_overlay(self, name, kind):
        key = (name, kind, self.char)
        img = self._btn_cache.get(key)
        if img is None:
            x0, y0, x1, y1 = HOT[name]
            reg, w, h = crop_rgba(self.base_rgba(self.char), SKIN_W, x0, y0, x1, y1)
            reg = button_down(reg, w, h) if kind == "down" else button_hover(reg, w, h)
            w2, h2, sc = scale_rgba(reg, w, h, self.z)
            img = self._btn_cache[key] = self.photo(w2, h2, sc)
        return img

    def draw_btn(self):
        cv = self.canvas
        cv.delete("btn")
        name, kind = (self.pressed, "down") if self.pressed else (self.hover, "hover")
        if not self.pressed and self.menu and self.menu.get("kind") == "lists":
            name, kind = "dropdown", "down"              # dropdown fica "afundado" enquanto o menu está aberto
        if name and name in HOT and not (name == "dropdown" and kind == "hover"):
            x0, y0 = HOT[name][:2]
            cv.create_image(self.cx(x0), self.cy(y0), anchor="nw", image=self.btn_overlay(name, kind), tags="btn")
        self.raise_layers()

    def glow_target(self):
        return {Pomodoro.RUNNING: "play", Pomodoro.PAUSED: "pause"}.get(self.pomo.state)

    def draw_glow(self):
        self.canvas.delete("glow")
        name = self.glow_target()
        if name:
            x0, y0, x1, y1 = HOT[name]
            self.rect(x0 + 2, y0 + 2, x1 - 2, y1 - 2, outline=GREEN_HI, width=max(2, round(self.z * 1.2)), tags="glow")

    def update_glow(self, now):
        if self.glow_target() == "pause":
            self.canvas.itemconfig("glow", state="normal" if int(now * 2) % 2 == 0 else "hidden")
        else:
            self.canvas.itemconfig("glow", outline=GREEN_HI if int(now * 1.6) % 2 == 0 else "#4fbf30")

    # ───────── desenho geral
    def raise_layers(self):
        for t in ("bg", "fx", "btn", "glow", "dd", "rows", "edit", "footer", "menu", "modal"):
            self.canvas.tag_raise(t)

    def draw(self):
        cv = self.canvas
        if len(self._img_cache) > 500:
            self._img_cache.clear()
        for t in ("rows", "dd", "footer", "edit", "menu", "modal", "btn", "glow"):
            cv.delete(t)
        self.draw_dd()
        if not self.shaded:
            self.draw_rows()
            self.draw_footer()
        self.draw_btn()
        self.draw_glow()
        self.draw_edit()
        self.draw_menu()
        self.draw_modal()
        self.raise_layers()

    def draw_dd(self):
        self.canvas.delete("dd")
        p = self.pomo
        txt = f"{p.label()} {p.mmss()}" if (self.shaded and p.state != Pomodoro.IDLE) else self.store.current
        self.put_ui(DD_X, DD_Y, self.fit_ui(txt, DD_MAX_X - DD_X, self.f_ui), GREEN, self.f_ui, ("dd",))
    def draw_rows(self):
        if self.store.is_note():
            return self.draw_note()
        cv, z = self.canvas, self.z
        tasks, sel = self.store.tasks, self.store.sel
        if not tasks:
            self.put_ui(TEXT_X, ROW_Y0, self.fit_ui("Duplo clique: nova tarefa", TEXT_MAX_X - TEXT_X, self.f_task),
                        INK_DIM, self.f_task, ("rows",))
            return
        bw = max(2, round(2.5 * z))
        for r in range(VISIBLE):
            i = self.scroll + r
            if i >= len(tasks):
                break
            t, yc = tasks[i], ROW_YS[r]
            if i == sel:
                self.rect(BAR_X[0], yc - BAR_H, BAR_X[1], yc + BAR_H, fill=self.pc["bar"], tags="rows")
            x0, x1 = BOX_X
            self.rect(x0, yc - BOX_H, x1, yc + BOX_H, outline=INK, width=bw, tags="rows")
            if t["done"]:
                w = x1 - x0
                pts = [x0 + .19 * w, yc - .05 * w, x0 + .52 * w, yc + .24 * w, x0 + 1.19 * w, yc - .66 * w]
                cv.create_line(*[v * z for v in pts], fill=CHECK, width=max(3, round(3.4 * z)),
                               capstyle="projecting", joinstyle="miter", tags="rows")
            right = TEXT_MAX_X
            if t.get("pomos"):
                badge = f"x{t['pomos']}"
                self.put_text(TEXT_MAX_X, yc, badge, BADGE, self.ts_small, ("rows",), anchor="e")
                right -= self.tw(badge, self.ts_small) + 4
            if not (self.edit and self.edit["idx"] == i):
                self.put_ui(TEXT_X, yc, self.fit_ui(t["text"], right - TEXT_X, self.f_task), INK, self.f_task, ("rows",))
        n = len(tasks)
        if n > VISIBLE:      # barra de rolagem
            top, bot = SCROLL_Y
            self.rect(SCROLL_X[0], top, SCROLL_X[1], bot, fill=self.pc["scroll"], tags="rows")
            th = (bot - top) * VISIBLE / n
            ty = top + (bot - top - th) * (self.scroll / (n - VISIBLE))
            self.rect(SCROLL_X[0], ty, SCROLL_X[1], ty + th, fill=BADGE, tags="rows")
    def footer_text(self):
        if self.note_editing:
            return "Editando anotação · Esc salva"
        p = self.pomo
        if self.flash_text and time.time() < self.flash_until:
            return self.flash_text
        if p.state == Pomodoro.IDLE:
            return "Hoje, " + datetime.now().strftime("%H:%M")
        txt = f"{p.label()} {p.mmss()}"
        if p.state == Pomodoro.PAUSED:
            txt += " ‖"
        if self.focus_task and p.phase == "focus":
            txt += " · " + self.focus_task["text"]
        return txt

    def draw_footer(self):
        self.canvas.delete("footer")
        if self.shaded:
            return
        txt, right = self.footer_text(), FOOT_MAX_X
        n = self.store.today_count()
        if n:
            badge = f"{n} pomo" + ("s" if n != 1 else "")
            self.put_text(FOOT_MAX_X, FOOT_Y, badge, BADGE, self.ts_small, ("footer",), anchor="e")
            right -= self.tw(badge, self.ts_small) + 5
        self.put_ui(FOOT_X, FOOT_Y, self.fit_ui(txt, right - FOOT_X, self.f_foot), INK, self.f_foot, ("footer",))
        self.raise_layers()
    def flash(self, text, secs=3.0):
        self.flash_text, self.flash_until = text, time.time() + secs
        self.draw_footer()

    # ───────── tick (animações + timer)
    def show_in_taskbar(self):
        """Janela sem borda (overrideredirect) some da barra de tarefas; no Windows marcamos o estilo de janela de aplicativo."""
        if sys.platform != "win32":
            return
        try:
            import ctypes
            user32 = ctypes.windll.user32
            GWL_EXSTYLE, WS_EX_APPWINDOW, WS_EX_TOOLWINDOW = -20, 0x00040000, 0x00000080
            hwnd = user32.GetParent(self.root.winfo_id())
            style = user32.GetWindowLongPtrW(hwnd, GWL_EXSTYLE)
            style = (style & ~WS_EX_TOOLWINDOW) | WS_EX_APPWINDOW
            user32.SetWindowLongPtrW(hwnd, GWL_EXSTYLE, style)
            self.root.withdraw()                  # o Windows só reconhece a mudança ao reexibir a janela
            self.root.after(30, self.root.deiconify)
        except Exception:
            pass

    def tick(self):
        try:
            now = time.time()
            ev = self.pomo.tick()
            if ev:
                self.on_pomo_event(ev)
            self.sync_char(quiet=bool(ev))
            self.update_fx(now)
            self.update_glow(now)
            if self.edit or self.note_editing:
                self.canvas.itemconfig("caret", state="normal" if int(now * 2) % 2 == 0 else "hidden")
            if now - self.last_slow >= 0.25:
                self.last_slow = now
                self.draw_footer()
                if self.shaded:
                    self.draw_dd()
        except Exception:
            log_error(traceback.format_exc())
        finally:
            self.root.after(50, self.tick)

    def on_pomo_event(self, ev):
        if ev == "focus_done":
            self.store.add_pomo(self.focus_task)
            self.store.save()
            self.snd.play("done")
            self.flash(f"Foco concluído! {self.pomo.label()} de {round(self.pomo.duration() / 60)} min", 8)
        else:
            self.focus_task = None
            self.snd.play("break")
            self.flash("Pausa acabou — ▶ para focar", 8)
        self.draw()

    # ───────── hit-test
    def hit_hotspot(self, gx, gy):
        for name in HOT_ORDER:
            if self.inside(HOT[name], gx, gy):
                return name
        return None

    def row_at(self, gx, gy):
        if self.shaded or not self.inside(NOTE, gx, gy):
            return None
        r = min(range(VISIBLE), key=lambda k: abs(gy - ROW_YS[k]))
        i = self.scroll + r
        if abs(gy - ROW_YS[r]) <= PITCH / 2 + 1 and i < len(self.store.tasks):
            return i
        return None

    # ───────── mouse
    def on_press(self, ev):
        self.root.focus_force()
        gx, gy = self.to_grid(ev.x, ev.y)
        if self.note_editing and not self.inside(NOTE, gx, gy):
            self.stop_note_edit()
        elif self.note_editing and not self.menu and not self.modal:
            p = self.note_at(gx, gy)
            self.note_pos, self.note_anchor, self.note_follow, self.note_dragging = p, p, True, True
            return self.draw()
        if self.modal:
            return self.modal_press(gx, gy)
        if self.menu:
            hit = self.menu_hit(gx, gy)
            self.swallow = True
            if isinstance(hit, int):
                self.menu_choose(hit)
            elif hit != "inside":
                self.close_menu()
            return
        self.swallow = False
        name = self.hit_hotspot(gx, gy)
        if self.edit and (name or self.row_at(gx, gy) != self.edit["idx"]):
            self.commit_edit()
        if self.edit and not name and self.row_at(gx, gy) == self.edit["idx"]:
            le = self.edit["le"]
            p = self.edit_pos_at(gx)
            le.pos, le.anchor = p, p
            self.edit_dragging = True
            return self.draw()
        if name:
            self.pressed = name
            if name not in ("play", "pause", "stop"):   # ▶ ⏸ ■ já tocam o próprio som
                self.snd.play("click")
            self.draw_btn()
            return
        i = self.row_at(gx, gy)
        if i is not None:
            self.store.sel = i
            if not self.store.is_note() and BOX_X[0] - 4 <= gx <= BOX_X[1] + 4:
                self.toggle_done(i)
            else:
                self.snd.play("tick")
                self.draw()
            return
        if not (not self.shaded and self.inside(NOTE, gx, gy)):
            self.drag = (ev.x_root - self.root.winfo_x(), ev.y_root - self.root.winfo_y())

    def on_release(self, ev):
        gx, gy = self.to_grid(ev.x, ev.y)
        if self.note_dragging:
            self.note_dragging = False
            return
        if self.edit_dragging:
            self.edit_dragging = False
            return
        if self.modal:
            return self.modal_release(gx, gy)
        if self.swallow:
            self.swallow = False
            return
        if self.pressed:
            name, self.pressed = self.pressed, None
            self.draw_btn()
            if self.hit_hotspot(gx, gy) == name:
                self.act(name, gx)
            return
        if self.drag:
            self.drag = None
            self.store.data["pos"] = [self.root.winfo_x(), self.root.winfo_y()]
            self.store.save()

    def on_double(self, ev):
        gx, gy = self.to_grid(ev.x, ev.y)
        if self.modal or self.menu or self.hit_hotspot(gx, gy) or self.shaded or not self.inside(NOTE, gx, gy):
            return
        if self.store.is_note():
            return None if self.note_editing else self.open_note()
        i = self.row_at(gx, gy)
        if i is None:
            self.new_task()
        elif gx > BOX_X[1] + 4:
            self.edit_task(i)

    def on_drag(self, ev):
        if self.edit_dragging and self.edit:
            gx, gy = self.to_grid(ev.x, ev.y)
            self.edit["le"].pos = self.edit_pos_at(gx)
            self.canvas.delete("edit")
            self.draw_edit()
            self.raise_layers()
            return
        if self.note_dragging and self.note_editing:
            gx, gy = self.to_grid(ev.x, ev.y)
            self.note_pos = self.note_at(gx, gy)
            self.canvas.delete("rows")
            self.draw_rows()
            self.raise_layers()
            return
        if self.drag:
            self.root.geometry(f"+{ev.x_root - self.drag[0]}+{ev.y_root - self.drag[1]}")

    def on_motion(self, ev):
        gx, gy = self.to_grid(ev.x, ev.y)
        if self.modal:
            return self.modal_motion(gx, gy)
        if self.menu:
            hit = self.menu_hit(gx, gy)
            h = hit if isinstance(hit, int) else None
            if h != self.menu["hover"]:
                self.menu["hover"] = h
                self.draw_menu()
            self.canvas.configure(cursor="hand2" if h is not None else "")
            return
        self._set_hover(self.hit_hotspot(gx, gy))

    def _set_hover(self, name):
        if name != self.hover:
            self.hover = name
            self.canvas.configure(cursor="hand2" if name else "")
            if not self.pressed:
                self.draw_btn()

    def on_wheel(self, ev):
        if self.shaded or self.edit or self.modal:
            return
        up = ev.num == 4 or getattr(ev, "delta", 0) > 0
        if self.menu:
            self.menu["off"] = max(0, self.menu["off"] + (-1 if up else 1))
            self.draw_menu()
            return
        self.scroll += -1 if up else 1
        self.clamp_scroll()
        self.canvas.delete("rows")
        self.draw_rows()
        self.raise_layers()

    def on_context(self, ev):
        gx, gy = self.to_grid(ev.x, ev.y)
        if self.modal or self.shaded:
            return
        if self.menu:
            self.close_menu()
        if self.hit_hotspot(gx, gy) == "dropdown":
            return self.open_list_menu()
        if not self.inside(NOTE, gx, gy):
            return
        if self.store.is_note():
            return self.open_menu([dict(label="Editar anotação", action=self.open_note),
                                   dict(label="Nova anotação…", action=self.new_note_prompt),
                                   dict(label="Limpar anotação", action=self.clear_note)], left=gx, top=gy)
        i = self.row_at(gx, gy)
        items = []
        if i is not None:
            self.store.sel = i
            self.draw()
            items += [dict(label="Editar", action=lambda: self.edit_task(i)),
                      dict(label="Concluir / reabrir", action=lambda: self.toggle_done(i)),
                      dict(label="Pomodoro nesta tarefa", action=lambda: self.focus_on(i)),
                      dict(sep=True),
                      dict(label="Subir", action=lambda: self.move_task(i, -1)),
                      dict(label="Descer", action=lambda: self.move_task(i, 1)),
                      dict(label="Excluir", action=lambda: self.delete_task(i)),
                      dict(sep=True)]
        items += [dict(label="Nova tarefa", action=self.new_task),
                  dict(label="Limpar concluídas", action=self.clear_done)]
        self.open_menu(items, left=gx, top=gy)

    # ───────── botões: ações
    def act(self, name, gx=0):
        if name == "arrows":
            x0, _, x1, _ = HOT["arrows"]
            return self.select_rel(-1 if gx < (x0 + x1) / 2 else 1)
        {"close": self.quit, "max": self.toggle_pin, "min": self.toggle_shade, "dropdown": self.open_list_menu,
         "play": self.cmd_play, "pause": self.cmd_pause, "stop": self.cmd_stop}[name]()

    def cmd_play(self):
        if self.pomo.state == Pomodoro.IDLE and self.pomo.phase == "focus":
            tasks, sel = self.store.tasks, self.store.sel
            self.focus_task = tasks[sel] if tasks and not tasks[sel]["done"] and not self.store.is_note() else None
        if self.pomo.state != Pomodoro.RUNNING:
            self.snd.play("start")
        self.pomo.start()
        self.sync_char(quiet=True)
        self.draw()

    def cmd_pause(self):
        if self.pomo.state == Pomodoro.RUNNING:
            self.pomo.pause()
            self.snd.play("pause")
        elif self.pomo.state == Pomodoro.PAUSED:
            self.pomo.start()
            self.snd.play("start")
        self.sync_char(quiet=True)
        self.draw()

    def cmd_stop(self):
        if self.pomo.state != Pomodoro.IDLE:
            self.snd.play("stop")
        self.pomo.stop()
        self.focus_task = None
        self.sync_char(quiet=True)
        self.draw()

    def toggle_play(self):
        self.cmd_pause() if self.pomo.state == Pomodoro.RUNNING else self.cmd_play()

    def focus_on(self, i):
        self.store.sel = i
        self.pomo.stop()
        self.cmd_play()

    def toggle_pin(self):
        self.pinned = not self.pinned
        self.root.attributes("-topmost", self.pinned)
        self.flash("Fixado no topo" if self.pinned else "Solto")

    def toggle_shade(self):
        self.commit_edit()
        self.close_menu()
        self.shaded = not self.shaded
        h = self.Hs if self.shaded else self.H
        self.canvas.itemconfig(self.bg, image=self.skin_photo(self.char, self.shaded))
        self.canvas.config(height=h)
        self.root.geometry(f"{self.W}x{h}+{self.root.winfo_x()}+{self.root.winfo_y()}")
        self.draw()

    def quit(self):
        self.commit_edit()
        self.store.data["pos"] = [self.root.winfo_x(), self.root.winfo_y()]
        self.store.save()
        self.root.destroy()

    # ───────── tarefas
    def changed(self):
        self.store.save()
        self.clamp_scroll()
        self.draw()

    def clamp_scroll(self):
        if self.store.is_note():
            n, vis = len(self.note_layout()), NOTE_VIS
        else:
            n, vis = len(self.store.tasks), VISIBLE
        self.scroll = max(0, min(self.scroll, max(0, n - vis)))
    def ensure_visible(self, i):
        if i < self.scroll:
            self.scroll = i
        elif i >= self.scroll + VISIBLE:
            self.scroll = i - VISIBLE + 1
        self.clamp_scroll()

    def select_rel(self, d):
        n = len(self.store.tasks)
        if n:
            self.store.sel = (self.store.sel + d) % n
            self.ensure_visible(self.store.sel)
            self.snd.play("tick")
            self.draw()

    def toggle_done(self, i):
        if self.store.is_note():
            return
        self.store.toggle(i)
        self.snd.play("check" if self.store.tasks[i]["done"] else "uncheck")
        self.changed()

    def move_task(self, i, d):
        self.ensure_visible(self.store.move(i, d))
        self.changed()

    def delete_task(self, i):
        if self.store.is_note():
            return
        self.commit_edit()
        if 0 <= i < len(self.store.tasks):
            self.store.remove(i)
            self.snd.play("stop")
            self.changed()

    def clear_done(self):
        n = self.store.clear_done()
        self.changed()
        self.flash(f"{n} concluída(s) removida(s)")

    def new_task(self):
        if self.store.is_note():
            return self.open_note()
        if self.shaded:
            self.toggle_shade()
        self.commit_edit()
        i = self.store.add("")
        self.ensure_visible(i)
        self.edit_task(i, is_new=True)

    def edit_task(self, i, is_new=False):
        if self.store.is_note():
            return self.open_note()
        if self.shaded or not (0 <= i < len(self.store.tasks)):
            return
        self.commit_edit()
        self.ensure_visible(i)
        self.edit = dict(idx=i, new=is_new, le=LineEdit(self.store.tasks[i]["text"]))
        self.draw()

    def draw_edit(self):
        self.canvas.delete("edit")
        if not self.edit:
            return
        i, le = self.edit["idx"], self.edit["le"]
        yc = ROW_YS[i - self.scroll]
        fx0, fx1 = TEXT_X - 4, TEXT_MAX_X + 2
        self.rect(fx0, yc - 9, fx1, yc + 9, fill=self.pc["edit"], outline=INK, width=max(2, round(self.z * 1.2)), tags="edit")
        maxc = max(2, int((TEXT_MAX_X - TEXT_X) * self.z // self.f_task.measure("M")))
        txt, cpos = le.view(maxc)
        sel = le.sel()
        if sel:
            a, b = max(sel[0], le.off) - le.off, min(sel[1], le.off + len(txt)) - le.off
            if a < b:
                x0 = TEXT_X + self.f_task.measure(txt[:a]) / self.z
                x1 = TEXT_X + self.f_task.measure(txt[:b]) / self.z
                self.rect(x0, yc - 8, x1, yc + 8, fill=self.pc["bar"], tags="edit")
        self.put_ui(TEXT_X, yc, txt, INK, self.f_task, ("edit",))
        cx0 = TEXT_X + self.f_task.measure(txt[:cpos]) / self.z
        self.rect(cx0, yc - 6.5, cx0 + 1.2, yc + 6.5, fill=INK, tags=("edit", "caret"))
    def commit_edit(self):
        if not self.edit:
            return
        idx, is_new, text = self.edit["idx"], self.edit["new"], self.edit["le"].text.strip()
        self.edit = None
        if text:
            self.store.set_text(idx, text)
        elif is_new:
            self.store.remove(idx)
        self.changed()

    def cancel_edit(self):
        if not self.edit:
            return
        idx, is_new = self.edit["idx"], self.edit["new"]
        self.edit = None
        if is_new:
            self.store.remove(idx)
        self.changed()

    # ───────── teclado
    def _clip(self):
        try:
            return self.root.clipboard_get()
        except Exception:
            return ""

    def on_key(self, ev):
        ks, ch = ev.keysym, ev.char or ""
        ctrl = bool(getattr(ev, "state", 0) & 0x4)
        le = self.modal["edit"] if (self.modal and self.modal.get("edit")) else (self.edit["le"] if self.edit else None)
        if self.modal:
            if ks in ("Return", "KP_Enter"):
                self.modal_activate(0)
            elif ks == "Escape":
                self.modal_cancel()
            elif le:
                le.key(ks, ch, ctrl, self._clip() if ctrl and ks.lower() == "v" else "", bool(getattr(ev, "state", 0) & 0x1), self._clip_set)
                self.draw_modal()
            return
        if self.note_editing:
            return self.note_key(ks, ch, ctrl, bool(getattr(ev, "state", 0) & 0x1))
        if self.menu:
            if ks == "Escape":
                self.close_menu()
            return
        if self.edit:
            r = le.key(ks, ch, ctrl, self._clip() if ctrl and ks.lower() == "v" else "", bool(getattr(ev, "state", 0) & 0x1), self._clip_set)
            if r == "enter":
                self.commit_edit()
            elif r == "escape":
                self.cancel_edit()
            else:
                self.draw_edit()
                self.raise_layers()
            return
        if ctrl and ks.lower() == "n":
            return self.new_task()
        {"space": self.toggle_play, "Up": lambda: self.select_rel(-1), "Down": lambda: self.select_rel(1),
         "Return": lambda: self.edit_task(self.store.sel), "F2": lambda: self.edit_task(self.store.sel),
         "Delete": lambda: self.delete_task(self.store.sel),
         "x": lambda: self.toggle_done(self.store.sel)}.get(ks, lambda: None)()

    # ───────── menu temático (desenhado no próprio canvas, no estilo da moldura)
    MENU_RH, MENU_SH = 13.0, 5.0

    def open_menu(self, items, right=None, left=None, top=0.0):
        self.menu = dict(items=items, hover=None, right=right, left=left, top=top, off=0, box=None, rects=[])
        self.snd.play("open")
        self.draw_menu()

    def layout_menu(self):
        m, items = self.menu, self.menu["items"]
        widest = max((self.f_ui.measure(i.get("label", "")) / self.z for i in items), default=80.0)
        w = max(112.0, widest + 34)
        avail = SKIN_H - 8 - m["top"]
        m["off"] = max(0, min(m["off"], len(items) - 1))
        vis, h = [], 8.0
        for k in range(m["off"], len(items)):
            ih = self.MENU_SH if items[k].get("sep") else self.MENU_RH
            if h + ih > avail and vis:
                break
            vis.append((k, ih))
            h += ih
        if m["right"] is not None:
            x0 = m["right"] - w
        else:
            x0 = m["left"]
        x0 = max(4.0, min(x0, SKIN_W - 4 - w))
        y0 = max(4.0, min(m["top"], SKIN_H - 4 - h))
        rects, y = [], y0 + 4
        for k, ih in vis:
            rects.append((k, y, y + ih))
            y += ih
        m["box"], m["rects"] = (x0, y0, x0 + w, y0 + h), rects
    def draw_menu(self):
        cv = self.canvas
        cv.delete("menu")
        if not self.menu:
            return
        self.layout_menu()
        m = self.menu
        x0, y0, x1, y1 = m["box"]
        self.rect(x0 + 2, y0 + 2, x1 + 2, y1 + 2, fill="#1c171f", tags="menu")          # sombra
        self.rect(x0, y0, x1, y1, fill=M_O, tags="menu")
        self.rect(x0 + 1, y0 + 1, x1 - 1, y1 - 1, fill=M_D, tags="menu")
        self.rect(x0 + 1, y0 + 1, x1 - 2, y1 - 2, fill=M_L, tags="menu")
        self.rect(x0 + 2, y0 + 2, x1 - 2, y1 - 2, fill=M_BG, tags="menu")
        for k, ry0, ry1 in m["rects"]:
            it = m["items"][k]
            if it.get("sep"):
                self.rect(x0 + 5, (ry0 + ry1) / 2 - .5, x1 - 5, (ry0 + ry1) / 2 + .5, fill=GREEN_D, tags="menu")
                continue
            hot, dim = (m["hover"] == k), it.get("dim", False)
            if hot and not dim:
                self.rect(x0 + 3, ry0, x1 - 3, ry1, fill=GREEN, tags="menu")
            col = M_BG if (hot and not dim) else (GREEN_D if dim else GREEN)
            yc = (ry0 + ry1) / 2
            if it.get("mark"):
                self.put_ui(x0 + 5, yc, ">", col, self.f_ui, ("menu",))
            self.put_ui(x0 + 15, yc, it["label"], col, self.f_ui, ("menu",))
            if "checked" in it:
                self.put_ui(x1 - 6, yc, "[x]" if it["checked"] else "[ ]", col, self.f_ui, ("menu",), anchor="e")
        self.raise_layers()
    def menu_hit(self, gx, gy):
        m = self.menu
        if not m or not m["box"] or not self.inside(m["box"], gx, gy):
            return None
        for k, ry0, ry1 in m["rects"]:
            it = m["items"][k]
            if ry0 <= gy < ry1 and not it.get("sep") and not it.get("dim"):
                return k
        return "inside"

    def menu_choose(self, k):
        action = self.menu["items"][k]["action"]
        self.close_menu()
        self.snd.play("tick")
        action()

    def close_menu(self):
        if self.menu:
            self.menu = None
            self.canvas.delete("menu")
            self.canvas.configure(cursor="")
            self.draw_btn()

    def open_list_menu(self):
        if self.menu:
            return self.close_menu()
        names = self.store.list_names()
        items = [dict(label=n + (" (nota)" if self.store.is_note(n) else ""), mark=(n == self.store.current),
                      action=lambda n=n: self.switch_list(n)) for n in names]
        items += [dict(sep=True),
                  dict(label="Nova lista…", action=self.new_list),
                  dict(label="Nova anotação…", action=self.new_note_prompt),
                  dict(label="Gerenciar lista >", action=self.open_manage_menu),
                  dict(label="Aparência >", action=self.open_look_menu),
                  dict(label="Som >", action=self.open_sound_menu)]
        if sys.platform == "win32":
            items.append(dict(label="Iniciar com o Windows", checked=autostart_enabled(), action=self.toggle_autostart))
        items.append(dict(label="Atalhos / ajuda", action=self.help))
        x1, y1 = HOT["dropdown"][2], HOT["dropdown"][3]
        self.open_menu(items, right=x1, top=y1 + 1)
        self.menu["kind"] = "lists"
        self.draw_btn()
    # ───────── diálogos temáticos
    def open_modal(self, title, lines, edit=None, buttons=()):
        self.close_menu()
        self.commit_edit()
        self.modal = dict(title=title, lines=list(lines), edit=edit, hover=None, pressed=None,
                          buttons=[dict(label=l, fn=f, rect=None) for l, f in buttons], box=None)
        self.snd.play("open")
        self.draw_modal()

    def layout_modal(self):
        m = self.modal
        mw = 214.0
        h = 8 + 15 + 6 + len(m["lines"]) * 15 + (6 + 18 if m["edit"] else 0) + 8 + 16 + 8
        x0, y0 = (SKIN_W - mw) / 2, max(NOTE[1] + 4, 255 - h / 2)
        m["box"] = (x0, y0, x0 + mw, y0 + h)
        m["xbox"] = (x0 + mw - 17, y0 + 4, x0 + mw - 5, y0 + 16)
        x = x0 + mw - 8
        for b in reversed(m["buttons"]):
            bw = self.f_ui.measure(b["label"]) / self.z + 14
            b["rect"] = (x - bw, y0 + h - 8 - 16, x, y0 + h - 8)
            x -= bw + 6
    def draw_modal(self):
        cv = self.canvas
        cv.delete("modal")
        m = self.modal
        if not m:
            return
        self.layout_modal()
        x0, y0, x1, y1 = m["box"]
        f = self.f_ui
        self.rect(x0 + 3, y0 + 3, x1 + 3, y1 + 3, fill="#1c171f", tags="modal")
        self.rect(x0, y0, x1, y1, fill=M_O, tags="modal")
        self.rect(x0 + 1, y0 + 1, x1 - 1, y1 - 1, fill=M_D, tags="modal")
        self.rect(x0 + 1, y0 + 1, x1 - 2, y1 - 2, fill=M_L, tags="modal")
        self.rect(x0 + 2, y0 + 2, x1 - 2, y1 - 2, fill=M_BG, tags="modal")
        self.put_ui(x0 + 9, y0 + 14, m["title"].upper(), GREEN_HI, f, ("modal",))
        bx0, by0, bx1, by1 = m["xbox"]
        self.rect(bx0, by0, bx1, by1, fill=B_FACE, outline=GREEN_D, width=max(1, round(self.z)), tags="modal")
        self.put_ui((bx0 + bx1) / 2, (by0 + by1) / 2, "X", GREEN_HI, f, ("modal",), anchor="center")
        self.rect(x0 + 8, y0 + 22, x1 - 8, y0 + 23, fill=GREEN_D, tags="modal")
        y = y0 + 34
        for ln in m["lines"]:
            self.put_ui(x0 + 9, y, ln, GREEN, f, ("modal",))
            y += 15
        if m["edit"]:
            fy = y + 3
            self.rect(x0 + 8, fy - 9, x1 - 8, fy + 9, fill="#071207", outline=GREEN_D,
                      width=max(1, round(self.z)), tags="modal")
            maxc = max(2, int((x1 - x0 - 26) * self.z // f.measure("M")))
            txt, cpos = m["edit"].view(maxc)
            sel = m["edit"].sel()
            if sel:
                a, b = max(sel[0], m["edit"].off) - m["edit"].off, min(sel[1], m["edit"].off + len(txt)) - m["edit"].off
                if a < b:
                    sx0 = x0 + 12 + f.measure(txt[:a]) / self.z
                    sx1 = x0 + 12 + f.measure(txt[:b]) / self.z
                    self.rect(sx0, fy - 7, sx1, fy + 7, fill=self.pc["bar"], tags="modal")
            self.put_ui(x0 + 12, fy, txt, GREEN_HI, f, ("modal",))
            cx0 = x0 + 12 + f.measure(txt[:cpos]) / self.z
            self.rect(cx0, fy - 6, cx0 + 1.2, fy + 6, fill=GREEN_HI, tags=("modal", "caret"))
        for k, b in enumerate(m["buttons"]):
            bx0, by0, bx1, by1 = b["rect"]
            down = (m["pressed"] == k)
            face = "#5a565b" if (m["hover"] == k and not down) else B_FACE
            self.rect(bx0 - 1, by0 - 1, bx1 + 1, by1 + 1, fill=M_O, tags="modal")
            self.rect(bx0, by0, bx1, by1, fill=B_D if not down else B_L, tags="modal")
            self.rect(bx0, by0, bx1 - 1, by1 - 1, fill=B_L if not down else B_D, tags="modal")
            self.rect(bx0 + 1, by0 + 1, bx1 - 1, by1 - 1, fill=face, tags="modal")
            self.put_ui((bx0 + bx1) / 2 + (.8 if down else 0), (by0 + by1) / 2 + (.8 if down else 0),
                        b["label"], GREEN, f, ("modal",), anchor="center")
        self.raise_layers()
    def _modal_btn(self, gx, gy):
        for k, b in enumerate(self.modal["buttons"]):
            if b["rect"] and self.inside(b["rect"], gx, gy):
                return k
        return None

    def modal_press(self, gx, gy):
        if self.modal.get("xbox") and self.inside(self.modal["xbox"], gx, gy):
            return self.close_modal()
        k = self._modal_btn(gx, gy)
        if k is not None:
            self.modal["pressed"] = k
            self.snd.play("click")
            self.draw_modal()

    def modal_release(self, gx, gy):
        m = self.modal
        if not m:
            return
        k, m["pressed"] = m["pressed"], None
        if k is not None and self._modal_btn(gx, gy) == k:
            return self.modal_activate(k)
        self.draw_modal()

    def modal_motion(self, gx, gy):
        k = self._modal_btn(gx, gy)
        if k != self.modal["hover"]:
            self.modal["hover"] = k
            self.canvas.configure(cursor="hand2" if k is not None else "")
            self.draw_modal()

    def modal_activate(self, k):
        if not self.modal or k >= len(self.modal["buttons"]):
            return
        fn = self.modal["buttons"][k]["fn"]
        self.close_modal()
        if fn:
            fn()

    def modal_cancel(self):
        self.close_modal()

    def close_modal(self):
        self.modal = None
        self.canvas.delete("modal")
        self.canvas.configure(cursor="")
        self.root.focus_force()

    def prompt(self, title, label, initial, on_ok):
        le = LineEdit(initial, 40)
        self.open_modal(title, [label], le, [("OK", lambda: on_ok(le.text)), ("CANCELAR", None)])

    def confirm(self, title, lines, on_yes):
        self.open_modal(title, lines, None, [("SIM", on_yes), ("NAO", None)])

    # ───────── listas e opções
    def switch_list(self, name):
        self.commit_edit()
        self.store.switch(name)
        self.scroll = 0
        self.changed()

    def new_list(self):
        self.prompt("Nova lista", "Nome da lista:", "", self._do_new_list)

    def _do_new_list(self, name):
        if name.strip():
            if not self.store.new_list(name):
                self.snd.play("error")
                self.flash("Nome inválido ou repetido")
            self.scroll = 0
            self.changed()

    def rename_list(self):
        self.prompt("Renomear lista", "Novo nome:", self.store.current, self._do_rename)

    def _do_rename(self, name):
        if name.strip() and name.strip() != self.store.current and not self.store.rename_list(name):
            self.snd.play("error")
            self.flash("Nome inválido ou repetido")
        self.changed()

    def delete_list(self):
        if len(self.store.list_names()) <= 1:
            self.snd.play("error")
            return self.flash("Precisa existir ao menos 1 lista")
        self.confirm("Excluir lista", [f'Excluir "{self.store.current}"', "e todas as tarefas dela?"], self._do_delete)

    def _do_delete(self):
        self.store.delete_list()
        self.scroll = 0
        self.changed()

    # ───────── anotações
    def note_text(self):
        return self.store.tasks[0]["text"] if (self.store.is_note() and self.store.tasks) else ""

    def note_layout(self):
        """Linhas visuais da anotação: (posição inicial no texto, trecho). Os trechos são fatias do texto,
        então a posição do cursor no texto e na tela são sempre convertíveis. Fica em cache enquanto o
        texto, o zoom e a fonte não mudam (rolar a roda não recalcula nada)."""
        text = self.note_text()
        key = (text, self.z, self.note_font_name)
        if key == self._nl_key:
            return self._nl_val
        maxpx = (TEXT_MAX_X - TEXT_X) * self.z
        f = self.f_note
        out, base = [], 0
        for para in text.split("\n"):
            if not para:
                out.append((base, ""))
            i = 0
            while i < len(para):
                j = i + 1
                while j < len(para) and f.measure(para[i:j + 1]) <= maxpx:
                    j += 1
                if j < len(para):
                    sp = para.rfind(" ", i, j)
                    if sp > i:
                        j = sp + 1
                out.append((base + i, para[i:j]))
                i = j
            base += len(para) + 1
        out = out or [(0, "")]
        self._nl_key, self._nl_val = key, out
        return out
    def note_caret(self, lay, pos):
        li = 0
        for k, (st, _) in enumerate(lay):
            if st <= pos:
                li = k
            else:
                break
        return li, pos - lay[li][0]
    def draw_note(self):
        lay = self.note_layout()
        n = len(lay)
        li = col = 0
        if self.note_editing:
            li, col = self.note_caret(lay, self.note_pos)
            if self.note_follow:          # só segue o cursor ao digitar/clicar, não ao rolar
                if li < self.scroll:
                    self.scroll = li
                elif li >= self.scroll + NOTE_VIS:
                    self.scroll = li - NOTE_VIS + 1
        if not self.note_text() and not self.note_editing:
            self.put_ui(TEXT_X, NOTE_Y0, "Duplo clique: escrever", INK_DIM, self.f_note, ("rows",))
            return
        self.note_follow = False
        self.scroll = max(0, min(self.scroll, max(0, n - NOTE_VIS)))
        sel = self.note_sel() if self.note_editing else None
        y = NOTE_Y0
        for k in range(self.scroll, n):
            if y > NOTE_BOTTOM:
                break
            if sel:
                st, chunk = lay[k][0], lay[k][1]
                a, b = max(sel[0], st) - st, min(sel[1], st + len(chunk)) - st
                if a < b:
                    x0 = TEXT_X + self.f_note.measure(chunk[:a]) / self.z
                    x1 = TEXT_X + self.f_note.measure(chunk[:b]) / self.z
                    self.rect(x0, y - 7, x1, y + 7, fill=self.pc["bar"], tags="rows")
            self.put_ui(TEXT_X, y, lay[k][1], INK, self.f_note, ("rows",))
            if self.note_editing and k == li:
                cx = TEXT_X + self.f_note.measure(lay[k][1][:col]) / self.z
                self.rect(cx, y - 7, cx + 1.2, y + 7, fill=INK, tags=("rows", "caret"))
            y += NOTE_LH
        if n > NOTE_VIS:
            top, bot = SCROLL_Y
            self.rect(SCROLL_X[0], top, SCROLL_X[1], bot, fill=self.pc["scroll"], tags="rows")
            th = (bot - top) * NOTE_VIS / n
            ty = top + (bot - top - th) * (self.scroll / (n - NOTE_VIS))
            self.rect(SCROLL_X[0], ty, SCROLL_X[1], ty + th, fill=BADGE, tags="rows")
    def fit_ui(self, text, maxw, font):
        """Corta o texto (em unidades da grade) para caber na largura, com reticências."""
        maxpx = maxw * self.z
        if font.measure(text) <= maxpx:
            return text
        while text and font.measure(text + "…") > maxpx:
            text = text[:-1]
        return text + "…" if text else ""

    def put_ui(self, x, yc, text, color, font, tags, anchor="w"):
        if text:
            self.canvas.create_text(self.cx(x), self.cy(yc), text=text, fill=color, font=font,
                                    anchor=anchor, tags=tags)

    def clear_note(self):
        if self.store.is_note() and self.store.tasks:
            self.store.tasks[0]["text"] = ""
            self.changed()

    def new_note_prompt(self):
        self.prompt("Nova anotação", "Nome da anotação:", "", self._do_new_note)

    def _do_new_note(self, name):
        if not name.strip():
            return
        if not self.store.new_note(name):
            self.snd.play("error")
            return self.flash("Nome inválido ou repetido")
        self.scroll = 0
        self.changed()
        self.open_note()

    def open_note(self):
        if not self.store.is_note():
            return
        if self.shaded:
            self.toggle_shade()
        self.commit_edit()
        self.close_menu()
        self.note_editing = True
        self.note_pos = len(self.note_text())
        self.note_anchor = None
        self.note_follow = True
        self.draw()

    def stop_note_edit(self):
        if self.note_editing:
            self.note_editing = False
            self.store.save()
        self.draw()

    def note_sel(self):
        a = self.note_anchor
        if a is None or a == self.note_pos:
            return None
        return (min(a, self.note_pos), max(a, self.note_pos))

    def note_at(self, gx, gy):
        """Posição no texto da linha/coluna clicada."""
        lay = self.note_layout()
        k = int((gy - NOTE_Y0 + NOTE_LH / 2) // NOTE_LH) + self.scroll
        k = max(0, min(k, len(lay) - 1))
        st, chunk = lay[k]
        target = gx - TEXT_X
        best, bestd = 0, None
        for c in range(len(chunk) + 1):
            d = abs(self.f_note.measure(chunk[:c]) / self.z - target)
            if bestd is None or d < bestd:
                best, bestd = c, d
        return st + best

    def note_key(self, ks, ch, ctrl, shift=False):
        text = self.note_text()
        n = len(text)
        pos = max(0, min(self.note_pos, n))
        anc = max(0, min(self.note_anchor if self.note_anchor is not None else pos, n))
        lo, hi = min(anc, pos), max(anc, pos)
        lay = self.note_layout()
        li, col = self.note_caret(lay, pos)
        lk = ks.lower()
        moves = ("Left", "Right", "Up", "Down", "Home", "End")

        def replace(a, b, new):
            nonlocal text, pos
            self.note_undo.append((text, pos))
            del self.note_undo[:-200]
            text = text[:a] + new + text[b:]
            pos = a + len(new)
            self.note_anchor = None

        if ks == "Escape":
            self.note_anchor = None
            return self.stop_note_edit()
        if ctrl and lk == "a":
            self.note_anchor, pos = 0, n
        elif ctrl and lk in ("c", "x"):
            if hi > lo:
                self._clip_set(text[lo:hi])
                if lk == "x":
                    replace(lo, hi, "")
        elif ctrl and lk == "z":
            if self.note_undo:
                text, pos = self.note_undo.pop()
                self.note_anchor = None
        elif ctrl and lk == "v":
            replace(lo, hi, self._clip().replace("\r", ""))
        elif ks in moves:
            if ks == "Left":
                np = _word_left(text, pos) if ctrl else max(0, pos - 1)
            elif ks == "Right":
                np = _word_right(text, pos) if ctrl else min(n, pos + 1)
            elif ks == "Up":
                np = lay[li - 1][0] + min(col, len(lay[li - 1][1])) if li > 0 else 0
            elif ks == "Down":
                np = lay[li + 1][0] + min(col, len(lay[li + 1][1])) if li + 1 < len(lay) else n
            elif ks == "Home":
                np = 0 if ctrl else lay[li][0]
            else:
                np = n if ctrl else lay[li][0] + len(lay[li][1])
            if shift:
                self.note_anchor = anc
            else:
                self.note_anchor = None
                if hi > lo and not ctrl and ks in ("Left", "Right"):
                    np = lo if ks == "Left" else hi
            pos = np
        elif ks == "BackSpace":
            if hi > lo:
                replace(lo, hi, "")
            elif pos:
                replace(_word_left(text, pos) if ctrl else pos - 1, pos, "")
        elif ks == "Delete":
            if hi > lo:
                replace(lo, hi, "")
            elif pos < n:
                replace(pos, pos + 1, "")
        elif ks in ("Return", "KP_Enter"):
            replace(lo, hi, "\n")
        elif ch and ch.isprintable() and not ctrl:
            replace(lo, hi, ch)
        self.store.tasks[0]["text"] = text
        self.note_pos = pos
        self.note_follow = True
        self.draw()
    # ───────── menus aninhados
    def open_sub_menu(self, title, items):
        self.open_menu([dict(label=title, dim=True), dict(sep=True)] + items +
                       [dict(sep=True), dict(label="< Voltar", action=self.open_list_menu)],
                       right=HOT["dropdown"][2], top=HOT["dropdown"][3] + 1)
        self.menu["kind"] = "lists"
        self.draw_btn()

    def open_look_menu(self):
        items = [dict(label=n, mark=(n == self.post), action=lambda n=n: self.set_post_color(n))
                 for n in POST_COLORS]
        items.append(dict(sep=True))
        items += [dict(label="Fonte: " + n, mark=(n == self.note_font_name), action=lambda n=n: self.set_note_font(n))
                  for n in NOTE_FONTS]
        self.open_sub_menu("Aparência", items)
    def open_manage_menu(self):
        names = self.store.list_names()
        self.open_sub_menu("Gerenciar lista", [
            dict(label="Renomear lista…", action=self.rename_list),
            dict(label="Excluir lista", action=self.delete_list, dim=len(names) <= 1),
            dict(label="Limpar concluídas", action=self.clear_done)])

    def open_sound_menu(self):
        items = [dict(label="Ativo", checked=self.snd.enabled, action=self.toggle_sound), dict(sep=True)]
        items += [dict(label=n, mark=(n == self.snd.pack), action=lambda n=n: self.set_sound_pack(n))
                  for n in SOUND_PACKS]
        self.open_sub_menu("Som", items)

    def set_sound_pack(self, name):
        self.snd.set_pack(name)
        self.store.data["pacote"] = self.snd.pack
        self.store.save()
        self.snd.play("tick")
        self.flash(f"Som: {self.snd.pack}")

    def _clip_set(self, text):
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(text)
        except Exception:
            pass

    def edit_pos_at(self, gx):
        """Posição no texto da edição da tarefa correspondente à coluna clicada."""
        le = self.edit["le"]
        maxc = max(2, int((TEXT_MAX_X - TEXT_X) * self.z // self.f_task.measure("M")))
        vis = le.text[le.off:le.off + maxc]
        best, bestd = 0, None
        for c in range(len(vis) + 1):
            d = abs(TEXT_X + self.f_task.measure(vis[:c]) / self.z - gx)
            if bestd is None or d < bestd:
                best, bestd = c, d
        return le.off + best

    def make_note_font(self, name):
        fams = set(self.tkfont.families(self.root))
        fam = next((f for f in NOTE_FONTS[name] if f in fams), "Courier")
        return self.tkfont.Font(self.root, family=fam, size=-round(13 * self.z))

    def set_note_font(self, name):
        if name not in NOTE_FONTS:
            return
        self.note_font_name = name
        self.store.data["fonte_nota"] = name
        self.store.save()
        self.f_note = self.f_task = self.make_note_font(name)
        self.flash(f"Fonte: {name}")
        self.draw()

    def post_palette(self):
        return {"bar": ui_color("#e3c92b", self.post), "edit": ui_color("#fff6b0", self.post),
                "scroll": ui_color("#e8cf3a", self.post)}

    def set_post_color(self, name):
        if name not in POST_COLORS:
            return
        self.post = name
        self.store.data["cor"] = name
        self.store.save()
        self.pc = self.post_palette()
        self._base.clear()
        self._skin.clear()
        self._btn_cache.clear()
        self.canvas.itemconfig(self.bg, image=self.skin_photo(self.char, self.shaded))
        self.flash(f"Post-it: {name.lower()}")
        self.draw()

    def toggle_sound(self):
        self.snd.enabled = not self.snd.enabled
        self.store.data["sound"] = self.snd.enabled
        self.store.save()
        self.snd.play("tick")
        self.flash("Som ligado" if self.snd.enabled else "Som desligado")

    def toggle_autostart(self):
        on = not autostart_enabled()
        try:
            set_autostart(on)
            self.flash("Vai abrir com o Windows" if on else "Início automático desligado", 4)
        except OSError as e:
            self.flash("Não consegui configurar o início automático", 5)
            log_error(f"autostart: {e}")

    def help(self):
        self.open_modal("Atalhos", ["ESPACO    play / pause", "SETAS     trocam a tarefa", "ENTER     edita a tarefa",
                                    "CTRL+N    nova tarefa", "X         conclui / reabre", "DELETE    apaga a tarefa",
                                    "DUPLO CLIQUE  edita ou cria", "BOTAO DIREITO  menu da tarefa"],
                        None, [("FECHAR", None)])


# ═════════════════════════════════════════ main
def enable_dpi_awareness():
    if sys.platform == "win32":
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass


def auto_zoom(root):
    sh = root.winfo_screenheight()
    for zz in (1.25, 1):           # padrão menor (era até 2); use --zoom para outro tamanho
        if SKIN_H * zz <= sh * 0.88:
            return zz
    return 1


def run(argv=None):
    global APP_TITLE
    ap = argparse.ArgumentParser(description="NOTES — sticker to-do + pomodoro")
    ap.add_argument("--zoom", type=float, default=None, help="tamanho da janela (1 a 3; padrão: automático)")
    ap.add_argument("--focus", type=float, default=25, help="minutos de foco")
    ap.add_argument("--short", type=float, default=5, help="minutos da pausa curta")
    ap.add_argument("--long", type=float, default=15, help="minutos da pausa longa")
    ap.add_argument("--every", type=int, default=4, help="pausa longa a cada N focos")
    ap.add_argument("--data", default=None, help="arquivo JSON de dados")
    ap.add_argument("--titulo", default=APP_TITLE, help="texto da barra de título (padrão: WIRED)")
    ap.add_argument("--autostart", choices=["on", "off"], help="liga/desliga o início com o Windows e sai")
    a = ap.parse_args(argv)
    APP_TITLE = a.titulo.upper()
    if a.autostart:
        set_autostart(a.autostart == "on")
        print("Início automático:", "ligado" if a.autostart == "on" else "desligado")
        return

    enable_dpi_awareness()
    store = Store(a.data or default_data_path())
    pomo = Pomodoro(a.focus * 60, a.short * 60, a.long * 60, a.every)
    sounds = Sounds(store.data.get("sound", True), store.data.get("pacote", "Grave"))

    import tkinter as tk
    root = tk.Tk()
    root.report_callback_exception = lambda et, ev, tb: log_error("".join(traceback.format_exception(et, ev, tb)))
    NotesApp(root, store, pomo, a.zoom or auto_zoom(root), sounds)
    root.mainloop()


def main(argv=None):
    try:
        run(argv)
    except SystemExit:
        raise
    except BaseException:
        show_error(traceback.format_exc())


if __name__ == "__main__":
    main()
