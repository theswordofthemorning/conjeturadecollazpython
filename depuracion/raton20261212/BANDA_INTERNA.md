# Qué tendría que fallar en cada escala

[Familias](MAPA_FAMILIAS.md) · [Regla de los siete saltos](SIETE_RELOJES.md) · [Prueba final en Lean](BandaRecortes.lean) · [Reproducción](#reproducción)

Trabajamos con los positivos y con T(n)=n/2 si n es par, (3n+1)/2 si es impar. Escribimos a∼b cuando Tⁱ(a)=Tʲ(b) para dos enteros i,j≥0 independientes. Todos los relojes de encuentro cuentan aplicaciones de T y pueden crecer sin límite. Con R(x)=9x+2 llamamos **acierto** a que x∼Rᵈ(x) para algún d entre 1 y 7. Un fallo requiere que ninguna de las siete trayectorias comparta el futuro de x, a ningún tiempo.

## Resultado

**Collatz equivale a probar un acierto para cada x de las familias 15k+2, 15k+5 y 15k+11, con k≥0.** Es una quinta parte de los positivos. La regla anterior pedía los cinco restos congruentes con 2 módulo 3. Otra selección suficiente conserva 2, 5, 8 y 14. Se puede elegir cualquiera de las dos selecciones completas.

Hay una forma local de esta equivalencia. Poner B=9^(2^74). Para cualquier entero Y≥1, sólo se piden aciertos en la banda cerrada que se indica, dentro de los restos elegidos. Los candidatos y los encuentros pueden salir de ella.

| Restos de x módulo 15 | Banda de x | Positivos cuya llegada a 1 se deduce |
|---|---|---|
| 2, 5, 8, 11, 14 | Y/2 ≤ x ≤ 6144·B·Y | 1 a 72Y |
| 2, 5, 11 | Y/2 ≤ x ≤ 1769472·B·Y | 1 a 288Y |
| 2, 5, 8, 14 | Y/2 ≤ x ≤ 1769472·B·Y | 1 a 288Y |

Si un positivo n no llega a 1, **cada fila exige un fallo en cada banda que alcance n en la última columna**. En las dos últimas filas el mismo fallo puede servir para ambas. Con C el factor de la segunda columna, las bandas de Y, (2C+1)Y, (2C+1)²Y, … son disjuntas. Fijada una Y inicial válida, hasta C·Y·(2C+1)ʲ habría al menos j+1 fallos distintos de la fila. Por tanto un conjunto finito de fallos es imposible. Bastaría obtener bandas buenas para valores arbitrariamente grandes de Y.

La constante explícita sirve para la demostración y excede cualquier barrido practicable. El número 2^74 acota posiciones en una sucesión de candidatos. **No da un plazo para T.** La existencia de los aciertos sigue abierta. El recuento por bandas disjuntas es una consecuencia escrita de las implicaciones verificadas por Lean.

## Cómo se reúnen los índices de una banda

Usar g(a) para la clase de equivalencia de 2a−1. Escribir H(a) si g(a)=g(2a) y D(a) si g(a)=g(a+1). Tres igualdades se comprueban aplicando T directamente.

| Igualdad | Relojes respectivos |
|---|---|
| g(2a)=g(3a) | 1 y 0 |
| g(4a−1)=g(a) | 3 y 1 |
| g(4a+1)=g(3a+1) | 2 y 0 |

En las dos primeras a≥1. En la última vale también a=0. Con H(a) se obtiene además g(a)=g(3a). Se pueden recorrer las igualdades en ambos sentidos. [Reglas en Lean](Banda.lean).

Supongamos H(a) en Y≤a≤384Y. Para 9Y≤n≤48Y y 3∤n se deduce D(n) por los [doce caminos afines](evidencia_banda_doce.txt) de n=18v+r. Por ejemplo, para r=2 los índices son

    18v+2, 72v+7, 96v+9, 32v+3, 8v+1, 6v+1, 18v+3.

Aquí sólo se invocan H(32v+3) y H(6v+1). Al comprobar los 102 pasos se revisan las cotas sólo donde se usa H.

Para extender D a todos los n entre 9Y y 36Y se hace inducción en el exponente de tres de n. Si n=3a se distinguen dos casos.

* Si n≤27Y o 3∤a, se pasa de 3a a 2a y a 4a usando H(2a). D(4a) se obtiene por inducción hasta 36Y o por el caso coprimo hasta 48Y. De 4a+1 se vuelve a 3a+1.
* Si n>27Y y 3∣a, se pasa de 3a a 2a. Se usa D(2a) por inducción y D(2a+1) por el caso coprimo. De 2a+2 se pasa a 3a+3. Con D(3a+2) y D(3a+1) se vuelve a 3a+1.

Así todos los g entre 9Y y 36Y son iguales. Desde un índice positivo menor se repite a↦4a−1 hasta entrar en la banda. El índice aumenta y el primer cruce queda por debajo de 36Y. Por esta vía entra también g(1). Todos los impares positivos hasta 72Y comparten futuro con 1 y los pares se reducen por divisiones. [Prueba del intervalo y de los extremos](BandaIntervalo.lean).

## Usar sólo índices impares

La identidad g(2a)=g(3a) implica H(2a) si y sólo si H(3a), aplicándola también en 2a. Llevar directamente 2ᵏv hasta 3ᵏv, con v impar, da una [primera ventana suficiente](BandaSiete.lean). Para conservar una proporción fija basta H en los impares de Y a 8192Y.

En efecto, sea n=2a en la banda original Y a 384Y. Se induce sobre el exponente de dos. Con n≤256Y se usa H(3a). En caso contrario se usa H(a) y la cadena

    g(2a) = g(a) = g(4a−1) = g(4a).

La última igualdad es D(4a−1). Su índice está entre 512Y y 768Y y es 3 módulo 4. Para esos índices hay [seis caminos](evidencia_banda_doce.txt) adicionales módulo 24 con 61 pasos. Sólo requieren H en impares del intervalo indicado. En ambas ramas baja en uno el exponente de dos. [Prueba de la reducción](BandaEscalas.lean).

## Pasar de H a los siete candidatos

Para H(m) basta 3m−1∼9m−1 porque T(2m−1)=3m−1 y T²(4m−1)=9m−1. Usaremos la [pareja de dos pasos](SaltoTrece.lean) que da z−1∼3z−1 si z≡3 módulo 4.

* Si m≡1 módulo 4, basta esa pareja con z=3m.
* Si m≡3 módulo 4, escribir w=3m y xᵢ=(9ⁱw−1)/4. Aquí xᵢ≡2 módulo 3. Hay siete sitios consecutivos 9ⁱ⁺ʲw−1, 0≤j≤6, ya unidos entre sí, con inicio i<2^74. En efecto, los [dos bloques certificados](SIETE_RELOJES.md#dos-bloques-comprobados) usan módulos 2^51 y 2^77. En el módulo 2^(k+3) las potencias de nueve repiten sus residuos al cabo de 2ᵏ pasos. Se puede tomar el exponente de llegada reducido a ese período.
* Si x₀,…,xᵢ₋₁ aciertan, la unión del bloque se propaga hacia atrás una posición por vez porque Rᵈ(xⱼ)=xⱼ₊ᵈ. En particular w−1∼9w−1. La pareja con z=9m une 9m−1 con 27m−1=9w−1. Esto da H(m).

El rango Y≤m≤8192Y implica Y≤2xᵢ y xᵢ≤6144·B·Y para 0≤i<2^74. Así se obtiene la primera fila. La prueba usa B como una cota de potencias y evita calcular sus dígitos. [Período y propagación](BandaSiete.lean) · [Bandas y excepciones](BandaEscalas.lean).

## Dos maneras de quitar familias

Para las otras dos filas se aplica la reducción de impares con escala interna 4Y. Se piden H(m) en impares entre Y y 2359296Y de los restos permitidos. De ahí se obtienen todos los H en impares entre 4Y y 32768Y. Las dos opciones están en la [lista de caminos](evidencia_banda_quince.txt).

| Opción | m permitido módulo 5 | Caminos de sustitución | Pasos | xᵢ módulo 15 |
|---|---|---:|---:|---|
| true | 0, 2, 3 | 16 | 249 | 2, 5, 11 |
| false | 1, 2, 3, 4 | 7 | 111 | 2, 5, 8, 14 |

Sólo hace falta sustituir los m≡3 módulo 4 de restos excluidos. Se subdividen sus progresiones y se conecta m con 2m. Si un paso requiere H(a) para a=2ᵗu con u impar, se usa H(3ᵗu). Cada camino comprueba que ese impar pertenece a los restos y al rango permitidos, o aplica directamente el caso 1 módulo 4. Las cotas de los índices sustitutos dan el factor 2359296=72·32768. Por 4xᵢ+1=9ⁱ·3m y 9≡−1 módulo 5 se obtienen los restos de xᵢ. La cota para xᵢ usa 1769472=3·2359296/4. [Reglas](BandaQuince.lean) · [Cambio de restos, cotas y equivalencia](BandaRecortes.lean).

**Por qué no se pueden intersectar las conclusiones sin otra prueba.** En la primera opción, el camino para m=60v+39 usa H(240v+155). Para este último índice x₀=180v+116 tiene resto 11. En la segunda opción, el camino para m=60v+35 usa H(240v+139), cuyo x₀=180v+104 tiene resto 14. Quitar simultáneamente 8, 11 y 14 deja sin justificación pasos de ambos certificados. Queda por construir otra conexión o una inducción que elimine esas dependencias.

## Reproducción

En este directorio ejecutar `sh comprobar_banda.sh`. El [control](comprobar_banda.sh) crea un directorio temporal, genera las tres tablas Lean desde [los caminos de vecinos](banda_doce.py) y [las sustituciones](banda_quince.py), coteja las dos evidencias y compila desde las dependencias locales. No requiere Mathlib. Las tablas generadas se eliminan al terminar.

Python busca caminos en pares de coeficientes enteros. Un segundo cálculo evalúa las aristas en índices concretos, incluidos extremos admisibles de Y, y verifica las incondicionales aplicando T. En las condicionales revisa el intervalo, la paridad o los restos requeridos. Son controles finitos. Lean 4.32.2 verifica las identidades, la cobertura y las implicaciones para todos los parámetros. Los `#print axioms` de los resultados de banda y de los dos recortes muestran sólo propext, Classical.choice y Quot.sound.
