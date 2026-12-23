# Seis subfamilias, cinco V y dos representantes

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Cómo se unen las V](CodexBUnirUves.md) · [Pruebas](CodexBPruebas.md)

Para cada \(n\ge0\) tomamos los seis viajeros de una fila. **Los seis
tienen el mismo futuro desde una V situada por encima de sus seis
puntos de partida.** Hasta allí, ninguno ha bajado siquiera al valor de
su propio inicio. Podemos excluir a cinco como posibles mínimos de una
clase y, en particular, como menor contraejemplo.

## Los viajeros

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia con
\(t=s+2^k3^h n\). El parámetro \(n\) es el mismo en las seis expresiones.
C es el mapa clásico y los pasos de la última columna se cuentan desde
la salida correspondiente hasta la última V.

| Fila | Padre r | s | Bits k | Tritos h | Inicio con n=0 | Pasos C |
|---|---:|---:|---:|---:|---:|---:|
| A | 94959 | 0 | 49 | 0 | 94959 | 84 |
| B | 192511 | 0 | 31 | 12 | 192511 | 54 |
| C | 180223 | 1 | 33 | 12 | 770047 | 56 |
| D | 360447 | 2 | 34 | 12 | 1540095 | 57 |
| E | 378651 | 4 | 38 | 10 | 2737947 | 63 |
| F | 453871 | 4 | 0 | 34 | 2813167 | 1 |

La desigualdad \(A(n)<B(n)<C(n)<D(n)<E(n)<F(n)\) vale en todas
las filas. Los seis padres aparecen en la [lista de los 6800](../../depuracion/zorro20261213/padres_tres_20261215.txt).
B, C, D y E pertenecen además a los [446 del recibo 16](../../depuracion/fase4_20261218/evidencia/recibo16/pendientes.csv).
Esto sitúa los ejemplos en el árbol. La pertenencia al recibo es una
propiedad del padre y no dice si un viajero concreto seguía pendiente.

## Las cinco uniones

Cada renglón da el **primer encuentro** de sus dos entradas, con relojes
libres. Los pasos se cuentan desde esas entradas.

| Entradas | Pasos C de cada una | Salida | Salida para n=0 |
|---|---:|---|---:|
| A y B | 56 y 26 | U | 37466590 |
| D y C | 31 y 30 | V | 337199314 |
| V y E | 17 y 54 | W | 120028468 |
| U y W | 26 y 7 | Y | 33758008 |
| Y y F | 2 y 1 | Z | 8439502 |

La última es \(Z(n)=3F(n)+1=8439502+589824\cdot3^{35}n\).
Cualquier sitio común a A y F es común a los seis, y recíprocamente.
Por tanto, si interesa qué sitios son comunes al grupo, se pueden
guardar sólo A y F. Si interesa saber si llegan al 1, basta A. Si se
busca el menor contraejemplo, **sólo A podría serlo entre estos seis**.

La [forma reducida](CodexBPizarra.md) de todos es
\(22812392+3^{48}n\). Es un sitio posterior al primer encuentro de las
seis entradas. El [mínimo afín](CodexBMinimoAfin.md) de esa forma es
A incluso permitiendo cualquier otra progresión entera de paso
positivo y cualquier plazo finito común.

**Demostrado en Lean.** [Verificador de brazos](cruces/CodexBBrazosAfines.lean) ·
[Cinco primeros encuentros y orden](cruces/CodexBSeisSubfamilias.lean) ·
[Descartes, ausencia de caída y dos representantes](cruces/CodexBCincoDescartes.lean) ·
[Forma común](cruces/CodexBReduccionClasica.lean) ·
[Mínimo afín](cruces/CodexBDosMinimosAfines.lean).

## Qué se gana dejando elegir un compañero para cada viajero

El mismo descarte funciona en subfamilias que contienen cada renglón
B a F anterior. Ahora los cinco compañeros pueden seguir caminos
distintos. Para la subfamilia \(P_r(s+2^k3^h n)\) se da un compañero
\(y+Bn\). Las fechas usan el atajo T.

| Renglón | r | s | k | h | y | B | Pasos T del viajero y del compañero |
|---|---:|---:|---:|---:|---:|---:|---|
| B | 192511 | 0 | 0 | 9 | 142439 | \(2^{33}\) | 16 y 33 |
| C | 180223 | 1 | 16 | 0 | 192511 | \(9\cdot2^{30}\) | 32 y 30 |
| D | 360447 | 0 | 1 | 0 | 180223 | \(9\cdot2^{16}\) | 17 y 16 |
| E | 378651 | 4 | 16 | 0 | 770047 | \(81\cdot2^{27}\) | 32 y 27 |
| F | 453871 | 4 | 0 | 14 | 2192831 | \(2^{41}\) | 16 y 41 |

En D basta **un bit y cero tritos**. Todo \(360447+589824(2n)\)
se junta con \(180223+589824n\). Es la mitad del padre original.
Para saber si eso aporta cobertura nueva habría que descontar antes
los certificados que ya la incluían. Aquí no se sumó nada a fase 4.
El criterio por reunión en el sitio directo existía en
[F4-256](../../depuracion/fase4_20261218/FIN_DE_RACHA.md).

**Demostrado en Lean.** [Inclusiones, cinco descartes y cuatro parejas a un bit](cruces/CodexBAmpliaSeis.lean).

## Cuatro encuentros de un bit

**Recuento exacto.** Entre las \(2\cdot6800\) subfamilias de un bit
y cero tritos por un lado y los 6800 padres sin subdividir por el otro
hay exactamente cuatro coincidencias de formas reducidas.

| Padre de x | t en x | x inicial | Padre de y con t=n |
|---:|---|---:|---:|
| 229375 | 2n | 229375 | 114687 |
| 360447 | 2n | 360447 | 180223 |
| 32767 | 1+2n | 622591 | 311295 |
| 163839 | 1+2n | 753663 | 376831 |

En las cuatro \(x=2y+1\). Para u igual a 7, 11, 19 o 23 respectivamente,
más \(36n\), se tiene \(x=2^{15}u-1,\ y=2^{14}u-1\). La fecha T es
17 y 16 respectivamente, con peso 15 y destino \((3^{15}u-1)/4\).
Los ocho padres estaban en el recibo 16. El recuento de coincidencias
usa las formas reducidas y la comparación exige el mismo parámetro.

[Programa](control/CodexBGruposPadres.py) · [Resultados](evidencia/CodexBGruposPadres.txt)
· [Descartes en Lean](cruces/CodexBAmpliaSeis.lean).

