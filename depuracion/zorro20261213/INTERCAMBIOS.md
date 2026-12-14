# Tritonas y Leonas · El vecino derecho y dos intercambios

[El Zorro de 3 Collatz](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Origen de las cuatro filas](QUINCE_MENOS.md) · [Lean](Intercambios.lean) · [Verificador](control_intercambios.py) · [Recuentos](evidencia_intercambios.txt) · [SQLite](VARIACIONES.md)

**Dos familias de pares llegan a la misma pregunta con los lados cambiados.** Al normalizar la pregunta para que su argumento vuelva a ser par, las dos pasan de disminuirlo a aumentarlo en el mismo paso, el 11. Una fórmula decide cuándo se produce ese cambio. La regla de fusión puede resolver casos a ambos lados de la frontera.

## De dónde sale el par

Usamos el atajo T sobre los enteros positivos, con T(n)=n/2 en pares y (3n+1)/2 en impares, sin detenerse en 1. La relación ∼ significa compartir algún valor de los caminos clásicos con relojes independientes. Puede adelantarse cualquier camino un número finito de pasos de T sin alterar la respuesta, por transitividad y simetría.

Llamamos P(x) a la pregunta **x∼3x+2**, con x>0. [Roy Burson, arXiv:1906.10566v2](https://arxiv.org/pdf/1906.10566v2#page=1) propone como condición suficiente P(x) para todo impar positivo. [Tritonas](../raton20261212/TRITONAS.md) estudia el otro vecino de 3x+1. La reducción local de abajo tiene prueba independiente.

En el [certificado de Ratón](QUINCE_MENOS.md) cuatro casos admiten el mismo visitante d=(n−3)/4. Escribamos n=2ᵗu−1 con t≥2 y u impar. Tras t pasos desde n y t−1 desde (n−1)/2, aparecen 3x+2 y x respectivamente, con x=3^(t−1)u−1. En las cuatro filas x es múltiplo de 4. Tras t−2 pasos desde d se está en w=3^(t−2)u−1, con x=3w+2. De 4∣x resulta w≡2 mod 4. En dos pasos T²(w)=T²(x) por [la segunda división de Vicuñas](../revision20261209/DESPUES_DE_LA_RAMPA.md). Así d hereda el camino del vecino.

| n de referencia | t | x mod 2ᴸ | L | t+L | Corte donde se usó |
|---:|---:|---:|---:|---:|---:|
| 39423 | 9 | 108 | 7 | 16 | 16 |
| 52223 | 10 | 56 | 6 | 16 | 16 |
| 59135 | 8 | 108 | 7 | 15 | 16 |
| 244735 | 10 | 108 | 7 | 17 | 18 |

Sumar cualquier múltiplo no negativo de 2 elevado al corte mantiene t y el resto indicado de x. Esto explica el visitante derecho para toda la fila. El visitante izquierdo sigue requiriendo su propio argumento.

## El intercambio y la escala de inducción

Para b≥0 se tienen las dos identidades siguientes.

| L | x | y | Tᴸ(x) | Tᴸ(3x+2) |
|---:|---:|---:|---:|---:|
| 6 | 64b+56 | 9b+8 | 27b+26 | 9b+8 |
| 7 | 128b+108 | 27b+23 | 81b+71 | 27b+23 |

En ambos casos el par termina en (3y+2,y), luego P(x)⇔P(y). Se comprueba en b=0 y por elevación con los pesos respectivos (3,1) y (4,2). El [control directo](control_intercambios.py) comprueba que son las primeras dos clases de intercambio entre múltiplos de cuatro a plazo ≤7, deteniéndose al primer retorno de la forma del par o a su fusión. Para valorar identidades de clases compara dos representantes separados por el módulo, puesto que sus paridades están fijadas.

En las dos filas y<x. Sin embargo, la pregunta que queremos inducir está restringida a argumentos **pares**. Para normalizar, descomponer y+1=2ˢq con q impar y tomar v=3ˢq−1. Durante los s pasos impares comunes el par sigue teniendo la misma forma, de modo que P(y)⇔P(v). Aquí v es positivo y par. Si v≡2 mod 4, T²(v)=T²(3v+2). Si v≡0 mod 4, queda la misma pregunta con argumento v.

En la primera fila y+1=9(x+8)/64 y en la segunda y+1=(27x+156)/128. Por tanto

    L=6     v+1 = (3/2)^s · 9(x+8)/64
    L=7     v+1 = (3/2)^s · (27x+156)/128.

Comparar con x+1 da **v<x si y sólo si L+s≤10**. Para el lado decreciente basta sustituir s=4 en la primera fila y s=3 en la segunda, con mínimos x=56 y x=108. Para el creciente se sustituyen s=5 y s=4. La expresión crece con s. En ambas filas la pendiente es 3⁶/2¹⁰ en el último paso favorable y 3⁷/2¹¹ en el primero desfavorable. El último cociente coincide con el del ciclo de −17. La coincidencia de pendientes por sí sola no identifica las dos trayectorias.

## Una reducción con 466 restos

**Collatz equivale a P(x) para los x positivos múltiplos de cuatro que cumplen las dos implicaciones**

    x≡56  mod 64    ⇒    x≡2040 mod 2048,
    x≡108 mod 128   ⇒    x≡1132 mod 2048.

Si Collatz vale, todos los pares comparten el 1. En sentido inverso, hacemos inducción fuerte sobre los pares positivos x. Si x≡2 mod 4 hay fusión en dos pasos. Si x cumple las dos implicaciones y es múltiplo de cuatro, se aplica la hipótesis. Si falla la primera, 32 no divide a 9b+9, luego s<5. Si falla la segunda, 16 no divide a 27b+24, luego s<4. En cualquiera de esos casos P(x)⇔P(v) con v par positivo menor, suficiente para la inducción.

Para un x impar se quitan los pasos impares comunes como antes y se aplica el resultado para los pares. Finalmente, cada n≥2 par baja en un paso. Si n=2x+1≥3, se tiene T(n)=3x+2∼x con 0<x<n. La inducción de [Ratón](../raton20261212/RATON.md) termina la equivalencia.

De los 512 restos múltiplos de cuatro se excluyen 31 de la primera fila y 15 de la segunda, disjuntas. Quedan 466, incluido el resto cero con representantes positivos. Esta lista clasifica **argumentos x de P**. La lista de 6800 clasifica **orígenes n de Ratón**. No se pueden restar las dos ganancias.

## Qué midió el tablero

Para cada L se toma la densidad relativa dentro de su fila, con igual peso entre los restos de x módulo 2ʰ. Cada uno de los dos coeficientes de b en y+1 es impar. Se sigue que s=j tiene peso 2^(−j−1) y, dado j, las dos opciones v≡0,2 mod 4 tienen igual peso. No hace falta postular independencia de las paridades de dos órbitas.

- **F** reconoce que la nueva pregunta par ha disminuido. Se necesita L+s+1≤h para ver la paridad de v y L+s≤10 para el descenso.
- **C** cierra la pregunta por fusión directa en los dos pasos posteriores a v. Exige v≡2 mod 4 y L+s+2≤h. Para s=0 se recuperan 184 mod 256 y 236 mod 512 de [Vicuñas](../revision20261210/COBERTURA_DE_VISITAS.md#después-de-los-t-impares).
- Un éxito exclusivo de F es una reducción a una pregunta menor. Un éxito de C proporciona una reunión sin recurrir a la inducción. Los huecos de este tablero sólo miden las dos reglas declaradas.

| L | h | Total | F | C | Ambas | F+C normalizada | Sólo C | Huecos |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 11 | 32 | 31 | 15 | 15 | 23/16 | 0 | 1 |
| 7 | 11 | 16 | 15 | 7 | 7 | 11/8 | 0 | 1 |
| 6 | 13 | 128 | 124 | 63 | 62 | 187/128 | 1 | 3 |
| 7 | 13 | 64 | 60 | 31 | 30 | 91/64 | 1 | 3 |
| 6 | 15 | 512 | 496 | 255 | 248 | 751/512 | 7 | 9 |
| 7 | 15 | 256 | 240 | 127 | 120 | 367/256 | 7 | 9 |

La suma supera uno antes de que C añada un caso. A 13 cifras, x=2040 da v=2186, y x=1132 da v=1214. Ambos pares se juntan a los 13 pasos a pesar de crecer. En cambio x=6136 da v=6560 y x=5228 da v=5588. En estos dos casos v crece y sigue siendo múltiplo de cuatro.

Para h≥12 quedan fuera de F exactamente 2^(h−11) restos de cada fila, por la condición módulo 2048. Para cada s desde 11−L hasta h−L−2, la mitad de la capa aporta casos de C fuera de F. Sumando, **sólo C aporta 2^(h−12)−1 y quedan 2^(h−12)+1 huecos en cada fila**. Al quitar el plazo, la fracción pendiente es 1/64 y 1/32 dentro de la respectiva fila, o 1/4096 de todos los x en cada una. Con estas reglas la fracción pendiente tiene límite positivo, aunque s sea finito para todo origen. Falta controlar las nuevas preguntas con v≥x y v≡0 mod 4, y las demás clases de partida.

## La regla conjunta no se decide a profundidad fija

El teorema `reduccion_ambas` permite excluir también todos los éxitos de C a plazo libre. Dentro de las dos filas sólo pide P(x) cuando v≥x y v≡0 mod 4. Fuera de ellas conserva los demás múltiplos de cuatro. La densidad natural del dominio resultante entre los x positivos es

    1/4 − 1/64 − 1/128 + 2/4096 = 465/2048.

Este valor es una densidad. **Ningún módulo binario fijo decide exactamente esta selección.** En efecto, fijado s≥11−L, escribir y+1=pb+d, con p impar. Las congruencias pb+d≡2ˢ y pb+d≡3·2ˢ módulo 2^(s+2) dan dos b distintos, iguales módulo 2^(s+1). Los dos x coinciden en sus L+s+1 cifras bajas. Ambos fallan F. Uno llega a v≡2 mod 4 y el otro a v≡0 mod 4. La primera respuesta queda resuelta y la otra sigue abierta para estas reglas. Se puede elegir s tan grande como se quiera.

Por tanto, una prueba de suficiencia con sólo 11 cifras y una selección más pequeña que exige leer una cantidad no acotada de cifras pueden coexistir. Esto localiza el coste de **aplicar esta mejora concreta**. La existencia de otra fórmula capaz de decidir más casos a profundidad fija sigue abierta.

La [continuación con Vicuñas](ORDEN.md) compara el descenso en otro representante del mismo par. El [coste de precisión](PRECISION.md) separa las cifras de dos y de tres.

## Alcance de la comprobación

[Intercambios.lean](Intercambios.lean) formaliza las equivalencias de los dos intercambios, la normalización positiva, la fusión, ambos umbrales y las dos reducciones. Las diez inspecciones de axiomas sólo usan `propext`, `Quot.sound` y, en parte, `Classical.choice`. El conteo de restos, el cálculo de densidades y la identificación del visitante d son argumentos escritos. El control por dos métodos calcula los 16 tableros de h=8 a 15. También comprueba 249 parejas que se separan al leer otra cifra, hasta s=128.

Tras [compilar las dependencias](QUINCE_MENOS.md#reproducción) se puede continuar en la misma carpeta y con el mismo entorno.

```bash
lean Intercambios.lean
python3 -B control_intercambios.py --hasta 15 --valoracion 128 --salida "$LEAN_PATH/intercambios.jsonl"
cmp "$LEAN_PATH/intercambios.jsonl" intercambios_20261213.jsonl
```
