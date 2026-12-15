# Ratón y Leonas · La misma identidad en cuatro progresiones

15 de diciembre de 2026 · [Primer caso](TRES_PASOS_MAS.md) · [Cinco excepciones](CUATRO_ENTRADAS_PIP.md) · [Control por índices](evidencia_cuatro_calendarios.txt)

**En cuatro progresiones de tres padres distintos se puede fijar cualquier origen y calcular su primera reunión afín.** Cuando la racha termina con PI y el primer par no dio descenso, hay un único visitante menor. Siempre cumple 9m=8n+7 y tarda tres pasos más que el origen.

## Cómo leer cada fila

Se usa [T en positivos y la condición F](TRES_PASOS_MAS.md#convención-y-límite). Para t≥0 tomar n=b+9·2ʰt. Desde el corte h, poner a=v₂(Tʰ(n)+1), y= T^(h+a)(n). La primera fecha es 24 cuando h=23 y a=0. En cualquier otro caso es H=h+a+2. Si y≡2 módulo 4 en este segundo caso, el reloj del menor es necesariamente H+3.

| Padre | b | h | Tʰ(b) | Peso | K | k |
|---:|---:|---:|---:|---:|---:|---:|
| 578671 | 9426031 | 21 | 21497930 | 14 | 18 | 186229 |
| 127087 | 40235119 | 23 | 68823101 | 15 | 21 | 897814 |
| 523375 | 18218095 | 23 | 31162475 | 15 | 21 | 754908 |
| 127087 | 134606959 | 27 | 388544015 | 18 | 24 | 1659632 |

En cada fila, el origen de la visita derecha en el corte h es (8n+7)/9 con reloj h+3. El izquierdo es (Tʰ(n)−2)/3 con reloj cero. Para cada a, la pendiente impar de Tʰ(n) permite escoger ambas salidas mediante una congruencia de t módulo 2^(a+2). El plazo no tiene cota uniforme en ninguna fila.

## Una sola comprobación de unicidad por progresión

En N=b+9·2ʰk, el valor Tʰ(N)+1 es múltiplo de 2ᴷ. La elección de K cumple la [cota de la racha](MESETA_UNIVERSAL.md). La [tabla](OtrasTardias.lean) comprueba las visitas iniciales y dos afirmaciones en h+K. En el centro sólo hay identidad. En el lado derecho sólo se admite el reloj máximo con el origen (8N+7)/9. El levantamiento de las dos trayectorias conserva esas propiedades.

* Si la racha es más larga, el [retroceso](RetrocesoRacha.lean) devuelve cualquier visitante derecho hasta K, quitando el mismo número de pasos en ambos relojes.
* Si es más corta, se prolonga el índice hasta forzar K impares. Una visita al lado derecho se prolonga también, porque 3x+2 lee los mismos impares que x. Al deshacer los impares se conserva el origen del visitante y la diferencia de relojes.
* Al retirar el desplazamiento de índice se necesita el coeficiente exacto del menor. Un reloj j=H+3 obliga a gastar todo el exponente de tres. La pendiente del menor es entonces 2^(H+3), y la del origen 9·2ᴴ. La identidad 9m=8n+7 se conserva en ambas direcciones.

[UnicoDerecho](UnicoDerecho.lean) demuestra la transmisión de la unicidad. La ausencia de plazo uniforme se deduce de la prueba del [árbol finito](ARBOL_FINITO.md). [CalendarioExtremo](CalendarioExtremo.lean) descarta el reloj cero salvo en el caso temprano. [CuatroCalendarios](CuatroCalendarios.lean) determina la primera fecha y la unicidad en la salida PI. En PP funciona el lado izquierdo. Lean 4.32.2 comprobó en ese orden UnicoDerecho, OtrasTardias, CalendarioExtremo y CuatroCalendarios, con las dependencias de [TodosLosIndices](TodosLosIndices.lean). La tabla sólo usa propext y los demás teoremas a lo sumo propext, Classical.choice y Quot.sound.

## Cuánto se añade

La primera fila ya estaba incluida en [PIP](PREFIJO_PIP.md). Las dos de corte 23 se sitúan tras a=1 y PI del estudio de [cuatro entradas](CUATRO_ENTRADAS_PIP.md), ahora con un reloj nuevo desde 23. Tras descontar las primeras visitas anteriores quedan las continuaciones que empiezan por III. En el corte 27, que sigue a la antigua a=3 y PIPI, queda la continuación que empieza por I. Aquí la a de la tabla se mide de nuevo desde el corte h.

El [control](control_cuatro_calendarios.py) comprueba ambas salidas para las longitudes 0 a 64. Para la masa recorre los índices físicos hasta 21 cifras del padre y cruza después por el resto del sitio. Tras descontar los desplazamientos, quedan 1911, 1818 y 473 unidades nuevas. El incremento es 2101/7130316800 de los 6800 padres. La unión alcanza 3530366259951/9345848836096, el 37,77470 %. Sigue abierta la reducción de los restantes orígenes.

    python3 -B control_cuatro_calendarios.py --ruta . --maximo 64
