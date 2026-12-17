# Ratón, Leonas, Cigarras y Vicuñas · Unicidad hasta tres, cobertura en seis

17 de diciembre de 2026 · C163, B154 y A153 · [Lista](LISTA_TERMINALES.md) · [Flechas de coste uno](FLECHAS_UNITARIAS.md) · [Evidencia](evidencia_umbral_entrante.txt)

T actúa sobre positivos, con a/2 en el par y (3a+1)/2 en el impar, incluso tras 1. En la lista libre se estudia **una sola flecha real** entre terminales mayores que 1. Se paga una unidad inicial y luego una por cada D, P o V. Las R son gratuitas. El coste cuenta unidades del reloj de entradas pares. Distinguimos el coste de una flecha del plazo de un prefijo del grafo de elegidos.

Cada origen s=sₙ es la única hoja de 16n+11 y satisface F(s)=36n+27, donde F(a)=3ʳv para a+1=2ʳv y v impar. Sea d=18n+13. Seguir desde d la prioridad R, D, P, V hasta el terminal t. Aquí R lleva a (2a−1)/3, D a (3a+1)/4, P a a/2 y V a (a−1)/2 para a impar con F(a)≡1 módulo 4. R se aplica en 2 módulo 3 y D en 1 módulo 4 por encima de 1.

## Dónde se pierde la unicidad

**Hasta coste tres un terminal tiene a lo sumo un antecesor.** Para t terminal mayor que 1, las siguientes son todas las posibilidades. U significa llegada sin bajadas desde d.

| Coste | Ruta desde d | Ecuación | Residuo de t |
|---:|:---|:---|:---|
| 1 | U | t=d | 4 módulo 9 |
| 2 | D | 4t=3d+1 | 10 módulo 27 |
| 2 | V | 2t+1=d | 6 módulo 9 |
| 3 | DD | 16t=9d+7 | 28 módulo 81 |
| 3 | DPR | 4t+1=d | 3 módulo 9 |
| 3 | DV | 8t+3=3d | 18 módulo 27 |
| 3 | VD | 8t+1=3d | 25 módulo 27 |

El primer hijo de D es 1 módulo 3 y el de V es múltiplo de tres. No cabe R en ellos. Tras D, un hijo par baja por P y luego R hasta (d−1)/4, múltiplo de tres. En los impares se consideran D y V. Tras V el hijo x es impar y F(x)≡3 módulo 4, por lo cual sólo puede seguir D. En ese caso x≡1 módulo 8 y el resultado es impar. Esto agota dos bajadas pagadas.

Recíprocamente, en cada fila el residuo y la imparidad de t hacen entero n≥0. En VD, d≡3 módulo 16 asegura F(d)≡1 módulo 4. En las filas terminadas en V se usa F(2t+1)=3F(t). El resto se verifica con las ecuaciones y la prioridad. Cada fila determina un solo n y los residuos son disjuntos. [FlechaDoble](FlechaDoble.lean), [CapasEntrantes](CapasEntrantes.lean) y [UmbralEntrante](UmbralEntrante.lean) prueban las rutas y la unicidad.

La cota es exacta. En t=39 se encuentran s₈=139 por DPR con coste tres y s₁₁=187 por VDV con coste cuatro. En el segundo caso se pasa por 211, 105, 79 y 39.

## Cómo llegar siempre

Si y≡3 módulo 4, la prioridad da el tramo siguiente desde 24y+13.

    24y+13 → 18y+10 → 9y+5 → 6y+3 → (9y+5)/2 → (9y+5)/4 → (3y+1)/2 → y
             D         P       R         D           P            R       R

Se pagan cuatro unidades en DPRDPRR. Para t terminal mayor que 1 se tiene t≡3 módulo 4 y t≡0 o 1 módulo 3.

- Si 3 divide t, tomar y=t.
- Si t≡1 módulo 3, tomar y=2t+1. Es múltiplo de tres, es 3 módulo 4 y admite V hasta t por F(y)=3F(t).

En ambos casos n=4y/3 da d=24y+13. Al sumar la unidad inicial, el coste es cinco o seis. [SeisEntrante](SeisEntrante.lean) certifica la cobertura y la colisión. El [mínimo exacto](PRECIO_ENTRANTE.md) decide cuándo hacen falta esas seis unidades.

Esta construcción garantiza una entrada en el grafo libre. El origen puede superar al destino. Para una inducción por tamaño se necesita además la comparación entre los dos valores.

## Control independiente

    python3 -B control_umbral_entrante.py --hasta 131072

El [control](control_umbral_entrante.py) calcula las fuentes de las siete filas, recorre las bajadas desde d y reconstruye el paso de sₙ a d por T. Para t≤131072 se comprueban 10923 terminales mayores que 1 y 7481 entradas de coste hasta tres. En la construcción universal se obtienen 5461 entradas de coste cinco y 5462 de coste seis. Se incluyen ambos orígenes de la colisión.
