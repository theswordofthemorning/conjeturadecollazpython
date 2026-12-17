# Ratón, Leonas, Cigarras y Vicuñas · Coste mínimo de una entrada

17 de diciembre de 2026 · C164, B155 y A154 · [Rutas de entrada](UMBRAL_ENTRANTE.md) · [Evidencia](evidencia_precio_entrante.txt)

## Regla completa

En la [lista libre](LISTA_TERMINALES.md) para T sobre positivos, sea K(t) el mínimo de los costes de **una** flecha real s→t con origen terminal s>1. Se exige que t sea terminal mayor que 1. El reloj cuenta entradas pares, con R gratuita y D, P y V de coste uno tras pagar la unidad inicial. Se permite cualquier origen y se excluyen esperas.

**K(t) depende sólo de t módulo 243. Su máximo es seis y lo alcanzan exactamente los terminales de las clases 61 y 142.** Aplicar la primera fila que corresponda, dejando la fila de seis para la excepción indicada.

| K | Condición sobre t | Clases nuevas módulo 243 | Primer terminal |
|---:|:---|---:|---:|
| 1 | 4 módulo 9 | 27 | 31 |
| 2 | 6 módulo 9 o 10 módulo 27 | 36 | 91 |
| 3 | 3 módulo 9, 18 o 25 módulo 27, o 28 módulo 81 | 48 | 39 |
| 4 | 1 módulo 9, 9 o 16 módulo 27, o 34 o 54 módulo 81 | 39 | 43 |
| 5 | restantes salvo 61 y 142 módulo 243 | 10 | 7 |
| 6 | 61 o 142 módulo 243 | 2 | 871 |

La columna de primeros terminales es un recuento finito. Las otras tres se deducen de las rutas, la exclusión de costes inferiores y el cálculo de residuos en Lean. Dividir el número de clases nuevas por 162 da la densidad natural condicional entre terminales. En efecto, para cada valoración de t+1, la condición binaria de terminal es independiente por restos chinos del residuo módulo 243 salvo la exclusión de 2 módulo 3. La [cota de cola](LEY_UNITARIA.md) justifica sumar las valoraciones. Así, K=6 tiene densidad 1/81 entre terminales.

## Construcción

Para un impar y múltiplo de tres con F(y)≡3 módulo 4 se admiten estas rutas desde d=18n+13. El coste incluye la unidad inicial y se detiene al alcanzar y, aunque todavía pueda haber más bajadas.

| y | d | Ruta | Coste |
|:---|:---|:---|---:|
| 6 módulo 9 | 2y+1 | V | 2 |
| 3 módulo 9 | 4y+1 | DPR | 3 |
| 18 módulo 27 | (8y+3)/3 | DV | 3 |
| 9 módulo 27 | (16y+3)/3 | DDPR | 4 |
| 54 módulo 81 | (32y+9)/9 | DDV | 4 |

Si y=t es terminal múltiplo de tres y faltan esas rutas, la [entrada universal](UMBRAL_ENTRANTE.md) cuesta cinco. Para t≡4 módulo 9 sirve d=t. Para t≡1 módulo 9 se usan D, DD cuando correspondan y, en los demás casos, DPRV desde 8t+5.

Para t≡7 módulo 9 se toma y=(4t−1)/3. Entonces y es múltiplo de tres, y≡1 módulo 8 y F(y)=3(y+1)/2≡3 módulo 4. Se usa la tabla de y y se añade D hacia t. Cuando falla la tabla se tiene t≡61 o 142 módulo 243 y se aplica la entrada universal de coste seis. [RutasEntrantes](RutasEntrantes.lean) y [PrecioEntrante](PrecioEntrante.lean) construyen estos testigos y prueban que el módulo 243 basta.

## Exclusión de rutas más baratas

Para costes hasta tres se usa la [clasificación previa](UMBRAL_ENTRANTE.md). Tras dos bajadas pagadas desde d y todas las R que les siguen, el valor x está en una de estas clases.

- DD da x≡28 módulo 81.
- DPR da x impar y x≡3 módulo 9.
- DV da x impar, x≡18 módulo 27 y x≢5 módulo 8. En efecto, F(x)≡3 módulo 4 por V.
- VD da x impar y x≡25 módulo 27.

Después de la tercera bajada pagada y sus R, el resultado z pertenece necesariamente a 1 módulo 9 o 16 módulo 27, o es impar y pertenece a 34 o 54 módulo 81, 9 o 12 módulo 27 o 4 módulo 9. Para comprobarlo, en D se sustituye 4z=3x+1, en V se usa 2z+1=x y en el único caso par se tiene 3z+1=x por PR. Es una cobertura suficiente para excluir. Si z es el destino, se han pagado cuatro unidades.

Queda descartar una bajada pagada adicional cuando t es extremo. Desde z par, P y las R necesarias llevan a un múltiplo de tres. Desde z impar, D requeriría 4t=3z+1 y V pediría 2t+1=z. Ninguna de las dos igualdades da un z en la cobertura para t≡61 o 142 módulo 243. [TerceraEntrante](TerceraEntrante.lean) y [OptimoEntrante](OptimoEntrante.lean) verifican la exclusión.

[MinimoEntrante](MinimoEntrante.lean) combina ambos sentidos en el enunciado universal, comprueba las desigualdades de la tabla y cuenta sus clases con el núcleo de Lean. **Un coste mínimo no implica un origen menor.** Tampoco se ha fijado el número de flechas que entran en cada terminal con costes superiores.

## Segundo cálculo

    python3 -B control_precio_entrante.py --hasta 262144

El [programa](control_precio_entrante.py) compara la regla acumulada con los mejores costes al recorrer las fuentes n de 0 a 699052. Ese intervalo contiene las rutas de la construcción para t≤262144 por sus fórmulas. Se cotejan también las hojas y el tramo de T de cada testigo. En los 21845 terminales se ven las 162 clases. Por coste creciente hay 3641, 4853, 6472, 5261, 1349 y 269 casos. La prueba de exclusión para n arbitrario es independiente de ese barrido.
