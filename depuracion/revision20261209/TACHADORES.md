# Vicuñas. Prueba de valor añadido por candidato al menor contraejemplo

Si existe un menor entero m≥2 que nunca llegue a 1, todo entero positivo menor que él sí llega. Podemos excluir m cuando alguna imagen suya cae estrictamente por debajo de m o cuando su camino se reúne con el de un entero menor conocido. Usamos T(n)=n/2 en par y (3n+1)/2 en impar. Medimos desde el arranque de m y del testigo. «Descenso» significa un valor **real** Tʲ(m)<m con 1≤j≤t. La desigualdad 3ˢ<2ʲ en la parte multiplicativa se coteja aparte.

## Qué añaden las dos familias originales

Para m≡8 (mod 9) se toma X=(m+1)/9; para m≡1 se toma X=(m−1)/9. Las dos familias son disjuntas al fijar m. Se comprueban el encuentro equilibrado de Vicuñas y también el encuentro libre Tⁱ(X)=Tʲ(m) para cualesquiera 0≤i,j≤t, con relojes y contadores diferentes permitidos.

**En todos los plazos t=0,…,32 el encuentro añade cero candidatos a los descartados por descenso real, en cada signo.** También son cero los enteros aislados adicionales por encuentro libre. La tabla da las clases supervivientes en **cada** signo, sobre 2ᵗ clases de esa familia módulo 9·2ᵗ. Las dos columnas de supervivencia (descenso solo y descenso con encuentro) son idénticas.

| t | 6 | 12 | 16 | 20 | 24 | 28 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Sobreviven ambos | 8 | 226 | 2114 | 27328 | 286581 | 3524586 | 41347483 |

El cómputo es sobre todos los enteros positivos de cada clase. Se ramifica X=x+2ʲq, q≥0, tomando x entre 1 y 2ʲ. Las posiciones al paso j son u+a q y v+9b q con a y b potencias de tres. Si b≥2ʲ, el término aditivo del mapa de m es no negativo y toda la clase está por encima o al nivel inicial en ese paso. Si b<2ʲ y v<m₀=9x±1, desciende toda la clase. Si b<2ʲ y v≥m₀ habría que recortar q por arriba. Este último borde fue comprobado y nunca ocurrió hasta 32, ni siquiera en el censo independiente sobre **todo** m≥2. El verificador Python trata también las clases parciales mediante su extremo. La igualdad de dos posiciones en un prefijo se reduce a igualar dos expresiones afines en q. Si sus pendientes difieren hay a lo sumo un entero q≥0. Sólo se omiten comparaciones en que la trayectoria de X queda estrictamente por debajo de m para toda la progresión y la de m sigue por encima o en m.

A tiempo ilimitado y suponiendo la convergencia de los menores de m, un descenso real o una reunión libre con el X indicado equivale a que m llegue a 1: si converge, pasa por 1 y X también. Para el certificado equilibrado esta equivalencia puntual no se sigue. Por ejemplo m=10 y X=1 descienden o alcanzan 1, pero sus fases en el ciclo 1,2 quedan opuestas para siempre. El límite en densidad es otra afirmación. El [censo ampliado y los testigos de adelanto](ADELANTO_TRIANGULAR.md) llevan el empate hasta 37 y prueban ganancia en los dos signos a plazos mayores.

## Qué ocurre al exigir que un mismo m sobreviva a todos los filtros

Una familia puede aportar algo aun cuando las dos triangulares empaten con descenso. Para **cada** k≥0, el número a=64k+7, menor que m=81k+10, sigue exactamente seis pasos de paridades 111010 y llega a m. Los puntos intermedios son 96k+11,144k+17,216k+26,108k+13 y 162k+20. Por ejemplo 71→107→161→242→121→182→91. El primer descenso propio de 91 se produce en el paso 45, al llegar a 61. Por tanto este certificado ya aporta a plazo 6. Toda la familia tiene m≡1 (mod 9). En la otra familia, cada m=9X−1 ya tiene el predecesor menor 6X−1, que llega en un paso.

Hicimos el censo conjunto con una colección especificada de **todas** las palabras inversas de hasta nueve pasos impares y pendiente directa estrictamente superior a uno. Si la palabra w tiene j pasos, s impares y término aditivo B, su testigo es a=(2ʲm−B)/3ˢ. Para 2ʲ<3ˢ sólo hay j≤14; el residuo m≡B·(2ʲ)⁻¹ (mod 3ˢ) garantiza la palabra, porque la identidad afín fija a módulo 2ʲ. Además se exige 0<a<m. Se comprobó incluso en el menor representante m≥2 de cada clase reclamada. Dos enumeraciones independientes, por palabras y por enteros sometidos a T, dan estas cifras.

| m mod 9 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Clases tachadas entre 2187, módulo 19683 | 0 | 383 | 2187 | 0 | 2187 | 2187 | 0 | 14 | 2187 |

Se cotejó que el conjunto de clases posibles por congruencia coincide con el conjunto de clases que tienen un testigo positivo desde el menor representante. No quedaron clases parciales. La [prueba de positividad para cualquier tope](LIMITES_PREDECESORAS.md) extiende el cotejo. Un múltiplo de tres sólo tiene antepasados obtenidos por duplicaciones, porque una salida impar del atajo nunca es divisible por tres.

Por el teorema chino de los restos, **cada** clase módulo 19683 se cruza con **cada** clase binaria de descenso, una vez por período. No se usa independencia estadística. En t=32, en m≡1 (mod 9), las 383 clases nuevas tachan 15 836 085 989 clases binarias-ternarias entre las que el descenso y la pareja original dejan vivas. En las nueve familias juntas sobreviven simultáneamente (19683−9145)·41347483 = **435 719 775 854 clases módulo 84 537 841 287 168**. El inventario consta de descenso, los dos encuentros originales cuando existen y todas las predecesoras de la colección indicada. Sobrevivir al inventario significa que se necesita otro certificado.

[Censo en C++ de ambos tipos de encuentro](censar_tachadores.cpp) · [Otra implementación por candidato y plazo explícito](cotejar_tachadores.py) · [Verificación inversa por palabras y semillas](criba_predecesoras.py) · [Familia de seis pasos en Lean](TernaVicunas.lean) · [Resultados exactos](evidencia_tachadores.txt).

Para cualquier t fijo, más allá de los cálculos de la tabla, el descenso real y el cruce de la parte multiplicativa difieren a lo sumo en finitos enteros: en una palabra con 3ˢ<2ʲ el descenso ocurre para m>B/(2ʲ−3ˢ), y sólo hay finitas palabras hasta t. Por tanto cualquier criba fija de clases ternarias elimina exactamente su fracción de los supervivientes al descenso en densidad natural, en cada plazo. Por ejemplo 10 mod 81 elimina un noveno de los supervivientes de la familia 1 mod 9 en ese sentido. Para todo t≥122, el encuentro de la familia 9X+1 añade descartes incluso tras cualquier tope finito de predecesoras. La [cota de ganancia simultánea](LIMITES_PREDECESORAS.md) es uniforme en ambos plazos.

[Qué destinos predominan entre quienes sobreviven](DESTINOS_TRAS_LA_CRIBA.md) aplica el teorema 13.30 de Petojević y Tamura y la ley del mínimo de Leen.

La [prueba ampliada de los alumnos](ENCUENTROS_CON_MENORES.md) permite alcanzar cualquiera de los puntos de m desde cualquier entero menor. El candidato 15 y el testigo 13 ilustran el primer plazo exacto con un paso impar en los múltiplos de tres.

El [censo conjunto](INVENTARIO_POR_CANDIDATO.md) calcula a t=32 cuántas clases adicionales se eliminan y cuántas siguen vivas tras pasar simultáneamente el inventario original y el encuentro en cualquier punto.
