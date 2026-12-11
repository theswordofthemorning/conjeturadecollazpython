# Vicuñas. Del único visitante a once en el primer descenso

Considérese la progresión m=2¹⁵⁰u−1, u≡3⁻¹⁵¹ módulo 2⁹⁰ y u≡8 módulo 9. Para **al menos 714387 por millón** de sus parámetros positivos, en densidad natural, el número de enteros positivos n<m que han alcanzado algún sitio de la órbita de m hasta el paso j inclusive es exactamente

| Sitios del candidato incluidos | Número de visitantes menores distintos |
|---|---:|
| 0 a j, para j<230 | 0 |
| 0 a j, para 230≤j≤239 | 1 |
| 0 a 240 | 11 |

Se usa el atajo T del laboratorio y se admite cualquier reloj del visitante, incluido cero. El visitante solitario es m−4. El paso 240 es el primer descenso de m y también el de m−4 respecto de su propio inicio. En efecto, toda aparición de un entero menor que m−4 en su camino antes de la cita habría introducido otro visitante en el paso 230 de m, y el descenso común es asintótico a 0,628218… m. En particular, ningún entero inferior a m−4 alcanza su camino antes de su descenso. La progresión es la de la [rampa de 150](RAMPAS_LARGAS_DEL_CUARTO.md); su fracción entre todos los enteros se obtiene multiplicando la densidad relativa por 1/(9·2²⁴⁰).

## Qué cambia en el paso 240

Sea y=T²⁴⁰(m), P=3¹⁵¹/2²⁴⁰. Ordenamos las palabras inversas desde y y escribimos 0 para duplicar y 1 para tomar el padre impar. Hasta 151 impares hay exactamente diez palabras de ganancia >P y dos de ganancia P. Las diez primeras son

    ε, 1, 10, 11, 110, 111, 1110, 11001, 11100, 1100101.

La vacía da y. Las nueve no vacías empiezan por el padre impar de y: hasta este paso el candidato venía de su padre par. Los diez orígenes son enteros menores que m para u suficientemente grande. Pendientes distintas separan los orígenes con sólo finitas excepciones, y las dos palabras de igual longitud y peso dentro de la lista tienen aditivos distintos. Los dos empates son el candidato y m−4. El segundo llega por el padre par. Por propagación, cualquier visita a un sitio anterior a 240 puede prolongarse al 240 por ese mismo padre par. Si no aparecen competidores de más de 151 impares, sólo queda m−4 en el tramo anterior. Su primera visita ocurre en 230 en densidad por el cotejo de paridades y la exclusión de relojes desequilibrados de la [rampa larga](RAMPAS_LARGAS_DEL_CUARTO.md). En cada plazo fijo las palabras de ganancia <P tampoco dan menores en densidad, y el control de imagen de un intervalo permite retirar el plazo.

La referencia ternaria del blanco es z₀=−2⁻⁹⁰. Al buscar en ella hasta 90 pasos, el árbol binario y el de tramos dan las mismas diez palabras estrictas. El máximo en esta parte es M=27/8. Para un primer cruce de M en todo el árbol de 151 impares, la referencia inversa entera −v a reloj ≥90 cumpliría v≤2⁻⁹⁰/M+151/3. Si el árbol no cruza M, en cualquier ganancia ≥P cumple v≤(2⁻⁹⁰+151M/3)/P<271. Se exploran en una única pasada ambos rangos, hasta v=270. Aparecen únicamente los dos empates v=1,5 a reloj 240, y queda probado también el máximo global M. Tanto la descomposición del aditivo como el recorrido entero con cola de paridades dan esas dos soluciones. El [algoritmo polinómico por residuo](MAXIMO_INVERSO_POR_RESIDUO.md) vuelve a encontrar las doce palabras y el valor M directamente.

## Masa de los visitantes adicionales

En grado 151 no hay palabra estricta y los únicos empates tienen reloj 240. Un prefijo detenido al tomar el padre impar número 151 tiene por tanto longitud 240+ℓ y ganancia P/2^ℓ para algún ℓ≥0. Para acotar su origen −v se usa la identidad del aditivo y un máximo Cᵣ en cada grado. Basta tomar Cᵣ igual al mayor entre M/16 y las ganancias enumeradas del grado r por encima de esa fracción. Las 63 palabras resultantes dan

    v ≤ F·2^ℓ,       F = (2⁻⁹⁰ + Σᵣ Cᵣ/3)/P < 22,26.

Como v es impar, hay a lo sumo (F·2^ℓ+1)/2 candidatos por largo. Para ℓ<16 se verifican todos por las dos pruebas finitas y se usa la [masa cuadrática condicionada Q₂](RAMPAS_LARGAS_DEL_CUARTO.md#cubrir-todos-los-grados-restantes), en el residuo −v+2^(150+ℓ)u módulo 9. Ningún prefijo corto permite un cruce adicional antes del segundo padre impar. La suma de masas es 27727939359/97710505984. Para ℓ≥16 la ganancia tampoco puede cruzar en el primer padre impar. Con max Q₂=492/91, todo lo que queda suma a lo sumo

    (492/91)·[F/2¹⁶ + 2/(3·4¹⁶)].

El complemento es ≥0,714387. Así se controlan en una sola estimación todas las visitas hasta el descenso y los diez nuevos orígenes en el descenso mismo. La fracción es un mayorante del error convertido en **cota inferior** para el conjunto descrito; su valor exacto sigue abierto.

[Cálculo reproducible](cotejar_salto_al_descenso.py) y [fracciones exactas](evidencia_salto_al_descenso.txt). Lean cubre el recorrido del representante en la [rampa larga](VicunasRampaLarga.lean) y la [cota general del aditivo](VicunasAditivoMaximo.lean). La enumeración de las diez palabras cortas y la estimación de densidad se comprueban mediante el código y la prueba escrita.
