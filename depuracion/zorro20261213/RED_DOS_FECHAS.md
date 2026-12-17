# Ratón, Leonas, Cigarras y Vicuñas · Los dos primeros pasos de la red

17 de diciembre de 2026 · C159, B150 y A149 · [Atajo](ATAJO_DERECHO.md) · [Evidencia](evidencia_dos_fechas.txt)

## Primer contacto

Tomar T(a)=a/2 en pares y (3a+1)/2 en impares positivos, continuado tras 1. En la [red](RED_HUELLAS.md) se admiten ambos lados x_q=9q+2 e y_q=81q+20 de índice 0≤q≤p. El límite es L=p+1. Se consideran las fechas 0…H en cada lado y todas las bajadas [P, D, R y V](LISTA_TERMINALES.md) desde cada fecha.

Supongamos H≤2 y que **todas las hojas de yₚ hasta H son al menos 54p+13**. El descenso desde yₚ a un código elegido menor que 2p+1 es equivalente a cumplir alguna de estas filas.

| Plazo | Residuo de p | Índice derecho visitante q | Ruta desde el visitante hasta 54p+13 |
|---|---|---|---|
| H≥1 | 12 módulo 27 | (16p−3)/27 | T, D |
| H≥2 | 8 módulo 81 | (32p−13)/81 | T, T, D |
| H≥2 | 14 módulo 81 | (64p−5)/81 | T, T, V, D |

La suficiencia de las filas vale sin la hipótesis de tamaño y para cualquier plazo mayor. Cada q es menor que p y q≡3 o 7 módulo 8. En las dos primeras filas se llega a 72p+17 antes de D. En la tercera se llega a 144p+35, donde V da 72p+17. La bajada R de yₚ da 54p+13. Siempre se puede compartir una hoja de este valor.

## Por qué la tabla es completa

Sea b un origen admitido. Toda hoja t≥54p+13 que aparece hasta el segundo paso satisface alguna de estas ecuaciones. Los pasos se leen de izquierda a derecha. Una fila expresa una condición necesaria para esa ruta. Los residuos de la última columna se refieren a b=81q+20.

| Fecha | Ruta | Ecuación | t módulo 243 |
|---:|---|---|---:|
| 0 | R | 3t+1=2b | 54q+13 módulo 243 |
| 0 | D | 4t=3b+1 | 76 |
| 1 | T D | 8t=9b+5 | 175 |
| 1 | T D D | 32t=27b+23 | 10 |
| 2 | T T D | 16t=27b+19 | 202 |
| 2 | T T D D | 64t=81b+73 | 91 |
| 2 | T T D D D | 256t=243b+283 | 190 |
| 2 | T T D D D D | 1024t=729b+1105 | 82 |
| 2 | T T V D | 32t=27b+11 | 40 |
| 2 | T T D V | 32t=27b+3 | 222 |

En fecha cero se aplica la [cota de una bajada](AislamientoCero.lean). En una fecha que aporta una hoja nueva la entrada anterior es impar y 3 módulo 4. Una R inmediata la devolvería al prefijo anterior. En la fecha dos, si la primera entrada fuera par, el tamaño tras una bajada sería insuficiente. Por tanto en las filas nuevas de fecha dos los dos primeros pasos son impares.

A partir de ahí se usa 4c≤3a+1 en cada bajada a→c. Se descarta toda continuación ya por debajo del umbral. Tampoco es terminal un valor 2 módulo 3. Por ejemplo, tras T,T,D,D queda (81b+73)/64, que es 1 módulo 3 y menor que 2t cuando esa rama da la hoja t buscada. Desde ahí sólo caben cero, una o dos D para alcanzar t. [HojasAltasDos.formas](HojasAltasDos.lean) prueba la lista completa.

Ningún b=9q+2 con q≤p alcanza el umbral mediante estas ecuaciones. Entre lados derechos, las nueve filas distintas de R tienen residuos diferentes. El residuo fija la fila y el valor de t recupera el origen. Dos orígenes distintos sólo pueden coincidir si interviene R. Por el tamaño, la R debe provenir de yₚ y t=54p+13. Sustituir este t en las otras filas deja exactamente las tres ecuaciones de visitantes. [CruceHojasAltas](CruceHojasAltas.lean) verifica la recuperación y el cruce.

Si no aparece visitante, ningún enlace sale de yₚ, ni siquiera con intermediarios sin obligación de ser elegidos. [RedDosFechas.exacto](RedDosFechas.lean) demuestra la equivalencia para caminos arbitrarios.

## Elegir las dos primeras fechas

**Para cada E∈{1,2,3} y cada N≥E hay infinitos elegidos derechos cuya primera fecha de descenso en la red es E y cuya primera hoja de código distinguido menor desde su propio origen aparece en N.** La [construcción con clase ternaria](FechaConAtajo.lean) conserva la cota de tamaño en todas las fechas anteriores a N. Se aplican por tanto las exclusiones anteriores hasta E−1.

Para E=1 tomar p≡12 módulo 27. Para E=2 tomar p≡8 módulo 81. Para E=3 tomar p=164+243m. En esta última clase se excluyen las tres filas y el [enlace de exponente dos](AtajoDerecho.lean) con q=43+64m da el contacto en tres pasos. En efecto, 4p+1=9(73+108m) y 27q+7=16(73+108m). [TresPlazosPropios.simultaneas](TresPlazosPropios.lean) incluye cada borde E=N. Para E>3 la tabla no decide la primera fecha.

## Control independiente

    python3 -B control_dos_fechas.py --indices 32768 --fecha 120

El [control](control_dos_fechas.py) cruza las hojas de cada yₚ con las de todos los lados izquierdos hasta p y todos los derechos anteriores. Para p=0…32767 cumplen la condición de tamaño 5121, 3713 y 3154 índices a plazos 0, 1 y 2. A plazo dos hay 2957 aislados, 118 contactos en uno y 79 en dos. Las tres poblaciones se seleccionan por separado. Además se comprueban 357 pares de fechas de la construcción modular. En estos últimos se cotejan las ramas del origen, la clase de exclusión y la ruta explícita del visitante.
