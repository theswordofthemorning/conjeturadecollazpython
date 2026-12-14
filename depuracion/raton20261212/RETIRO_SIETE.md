# Cómo retirar trece fases sin acotar el encuentro

[Prueba de fuego](FUEGO_ONCE.md) · [Criterio inicial](FAMILIA_ONCE.md) · [Equivalencia en Lean](TreceFases.lean) · [Combinación con el descenso](VeintitresOnce.lean) · [Relojes en Lean](EsperaOnce.lean) · [Control entero](retirar_fases.py) · [Salida exacta](evidencia_retirar_fases.txt)

## Enunciado

En los enteros positivos, T(n)=n/2 si n es par y (3n+1)/2 si es impar. Cada reloj cuenta iteraciones de T desde cero. Escribimos u∼v si existen i,j≥0 con Tⁱ(u)=Tʲ(v). Los tiempos son independientes. Sea R(x)=9x+2. Llamamos acierto en x a la existencia de 1≤d≤7 con x∼Rᵈ(x).

**Collatz equivale a exigir acierto en los x=15k+11, k≥0, que quedan después de retirar simultáneamente**

- los x con 2^e divisor de x+h en cualquiera de las trece filas siguientes,
- los k congruentes con 4 076 733 módulo 3^15.

[Retiro.trece](TreceFases.lean) certifica la equivalencia con la primera retirada. [Retiro.juntas](VeintitresOnce.lean) certifica ambas a la vez. Las excepciones originales −37 y −82, desde 8 y 6 pasos respectivamente, ya tienen [acierto incondicional](FuegoOnce.lean) y se pueden omitir por separado. Los umbrales son suficientes. No se afirma que sean mínimos.

**Alcance.** La equivalencia elimina obligaciones independientes. La reunión de cada pareja aún depende de la hipótesis en los casos restantes. La nueva familia de −472 demuestra que la espera sin cota sigue presente.

## Los trece traslados

Para una fila escribir x+h=2^e t con t positivo, par o impar. Definir

    y = 2^f · 3^m t − b.

En todas las filas y>x, y es par e y≡11 módulo 15. El valor c determina el orden de las dos ramas. Se cumplen las dos identidades exactas

    T^e(x)       = T^f(R^c(y)),
    T^e(R^d(x))  = T^f(R^(1−c)(y)).

| h | d | e | b | f | m | c |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 15 | 472 | 25 | 0 | 0 |
| 5 | 1 | 22 | 118 | 23 | 3 | 1 |
| 7 | 2 | 18 | 280 | 16 | 5 | 0 |
| 17 | 2 | 22 | 8992 | 28 | 2 | 1 |
| 25 | 1 | 21 | 10870 | 22 | 5 | 1 |
| 55 | 3 | 44 | 1198 | 47 | 1 | 0 |
| 41 | 4 | 69 | 7738 | 75 | 1 | 0 |
| 61 | 1 | 71 | 340 | 74 | 0 | 1 |
| 91 | 1 | 70 | 11476 | 68 | 6 | 1 |
| 10 | 1 | 53 | 472 | 55 | 3 | 1 |
| 136 | 3 | 85 | 4666 | 87 | 2 | 0 |
| 68 | 6 | 72 | 4672 | 53 | 16 | 0 |
| 34 | 1 | 53 | 7744 | 58 | 2 | 1 |

El valor de A=ν₂(x+h) puede ser arbitrariamente grande. La fila se aplica al entero recibido desde A≥e. Para −1 produce y=1024(x+1)−472 desde A=15. Para −5 produce y=54(x+5)−118 desde A=22, con las ramas cruzadas. Para −7 produce y=243(x+7)/4−280 desde A=18, con d=2.

**Cómo se obtienen.** Extendemos T a los enteros negativos para calcular cada prefijo. Para el par de partida seguimos −h y Rᵈ(−h). Para el de llegada seguimos −b y R(−b). Buscamos coincidencias de ambos sitios después de e y f pasos, permitiendo el intercambio. Al contar las salidas impares se añaden dos por cada aplicación de R en el origen de esa rama. La diferencia de los pesos ajustados, partida menos llegada, debe ser el mismo entero m≥0 en los dos enlaces. Esto asegura la igualdad de los coeficientes de t. Basta entonces verificar el resto módulo 15 para t de 0 a 14, y las desigualdades 2^f 3^m>2^e+b, f>0 y b par. [Coincide, transferir y verificar](RetiroSiete.lean) formalizan las condiciones. El [control independiente](retirar_fases.py) aplica T directamente a dos valores admisibles de t. Estos determinan las dos funciones afines porque los prefijos de paridad están fijados.

**Corrección del intento inicial.** Desde −547=R²(−7), T llega a −1 en 17 pasos con cinco salidas impares. Por eso para x+7=2^17 t se tiene T^17(R²(x))=3^9 t−1. El candidato descartado y₀=729(x+7)/4096−1 da T^5(y₀)=3^11 t−1. La desigualdad invalida ese traslado. En la fila correcta, x+7=2^18 t da

    T^18(x)      = T^16(y)    = 3^12 t−7,
    T^18(R²(x))  = T^16(R(y)) = 3^10 t−1.

## Por qué alcanza con aciertos de siete opciones

Por transitividad y simetría de ∼, cada fila prueba x∼Rᵈ(x) si y sólo si y∼R(y). Hay que deducir específicamente el primer salto de y. Para y par de la familia 11 basta que tengan acierto todos los Rⁱ(y) con 0≤i<2^48. Esos números siguen siendo pares de la familia 11.

En efecto 4y+1≡1 módulo 8. El [bloque de siete para pares](BloquesTrece.lean) se alcanza en una posición menor que 2^48 por [acotado](BandaSiete.lean), usando 4Rⁱ(y)+1=9ⁱ(4y+1). Si los siete sitios consecutivos desde una posición ya están unidos, un acierto en su predecesor lo une a uno de ellos. Se retrocede hasta cero. [Retiro.par](RetiroSiete.lean) realiza el argumento. La potencia de dos acota posiciones en la sucesión de R. Los relojes de T permanecen libres.

### Primero se recuperan las cuatro fases pares

Supongamos acierto en los pares conservados. En las cuatro filas pares f≥53 y b pertenece a {472,4666,4672,7744}. Hay que demostrar que los Rⁱ(y) usados para recuperar la fila están entre los conservados.

Para caer en cualquier fila par con parámetro h′ sería necesario

    9^i(4b−1) ≡ 4h′−1   módulo 2^55.

Esto resulta de y≡−b módulo 2^53 y de que todos los umbrales pares son al menos 53. Para cada una de las dieciséis parejas, la congruencia módulo 2^51 determina un único i en [0,2^48). La identidad 9^(2^k)=1+2^(k+3)·impar da el orden exacto 2^k módulo 2^(k+3) por inducción. Multiplicar por 4b−1 conserva la distinción. Los [dieciséis índices](evidencia_retirar_fases.txt) satisfacen la congruencia débil y todos fallan módulo 2^55. [Orden y unicidad](PosicionesOnce.lean) y [certificados](TreceFases.lean).

La clase retirada por el descenso de 23 pasos exige x≡2 módulo 27. Para las cuatro filas, 27 divide y+b, porque m≥3 o porque m=2 y 3 divide t. Ninguno de esos cuatro b da −b≡2 módulo 27. A partir de i=1, Rⁱ(y)≡20 módulo 27 por y≡2 módulo 3. Así se recuperan las cuatro fases pares sin usar la clase del descenso. Esta separación es lo que permite combinar las retiradas.

### Descenso de 23 pasos

Sean t≥0, k=4 076 733+3^15 t, r=2 383 325+2^23 t, x=15k+11 e y=15r+11. Entonces r<k, y es par y

    T^23(y)=x,    T^23(R(y))=R(x).

Se comprueban las dos igualdades en t=0 con quince salidas impares en cada camino. Al añadir 2^23·15t a y, los dos resultados aumentan respectivamente en 3^15·15t y 3^15·135t. En particular x∼R(x) si y sólo si y∼R(y).

Para obtener el primer salto de y, sus candidatos con i≥1 son pares con resto 20 módulo 27, cubiertos por la hipótesis o por la recuperación anterior. Para i=0, y puede pertenecer otra vez a la clase del descenso. Se aplica inducción fuerte porque y<x. Esto recupera la clase completa, incluidos sus miembros impares.

**Profundidad exacta.** Definir E(k)=5 960 299k+6 281 889. Un paso es posible exactamente si 3^15 divide E(k). En efecto la pendiente es una unidad módulo 3 y el residuo de k ya está normalizado. Se tiene 3^15 E(r)=2^23 E(k). [Retiro.profundidad](VeintitresOnce.lean) certifica que existen d pasos sucesivos si y sólo si 3^(15d) divide E(k). La longitud máxima es ⌊ν₃(E(k))/15⌋. El extremo inferior r₀ de la cadena se obtiene de E(r₀)=E(k)·2^(23d)/3^(15d) con d máximo. Sólo es una base para esta regla.

En cualquier clase fija de k módulo 2^a, la proporción natural que permite al menos d pasos es exactamente 3^(−15d) por coprimalidad. Esto incluye cada prefijo binario admisible de x y cada altura exacta de imitación. Las cadenas son finitas en cada k y de longitud arbitraria al variar k.

### Finalmente se recuperan las nueve fases impares

Ya se tienen todos los aciertos pares. Por [Retiro.par](RetiroSiete.lean) se dispone del primer salto en cada y par. Las nueve filas impares terminan en tales parejas y se recuperan de inmediato. Esto prueba el sentido suficiente. En el sentido directo, si todos los positivos llegan a 1, sus órbitas se encuentran en 1.

## Dónde reaparecen los relojes largos

Si los sitios de llegada de una fila se reúnen en tiempos u,v, en el orden de la fila, sumar a ambos q=max(0,f−min(u,v)). Los relojes de partida pasan a ser

    i=e+u+q−f,    j=e+v+q−f.

[Retiro.conserva](EsperaOnce.lean) certifica esa fórmula. Por la [barrera del prefijo](FUEGO_ONCE.md), max(i,j)>A. Como q≤f, necesariamente max(u,v)>A−e. En la fila −7 se hereda incluso max(u,v)>A+L−18 para A≥4752+330L. Los enlaces de la tabla son cortos porque trasladan la pregunta. La espera se encuentra en la reunión de las dos ramas del representante.

**Ejemplo que sigue en el criterio reducido.** Sea y=81·2^B−472 con B=55+4n, n≥0. Es la imagen de x=3·2^(B−2)−10 por la fila de −10. También es la imagen de x′=81·2^(B−10)−1 por la fila de −1. Ambos están en la familia 11. Por [Retiro.ejemplos](EsperaOnce.lean), y está entre los conservados para todo n. En este ejemplo las dos preguntas se reducen al mismo primer salto, una con cruce y la otra sin cruce.

**Un descenso directo para −10.** La coincidencia de las imágenes de −10 y −1 sugiere comparar los orígenes. De hecho basta x+10=256u, x≡11 módulo 15, desde la altura 8. Sea z=27u−1. Entonces z≡11 módulo 15 y

    T^8(x)=243u−7=R(z),    T^8(R(x))=27u−1=z,    z<R(z)<x.

Por tanto x∼R(x) si y sólo si z∼R(z). [Retiro.ocho](EsperaOnce.lean) certifica las identidades y las desigualdades. Para u=6, las dos ramas de 1526 y 13736 alcanzan 1451 y 161, respectivamente. En cuanto al encuentro de los dos lados, z+1=27u conserva la imitación a altura A−8 si ν₂(x+10)=A. Esta observación por sí sola no rebaja el umbral de 53 de la retirada conjunta. En ella se necesita controlar las demás posiciones de R.

Más generalmente, para y>0, y≡11 módulo 15 e y+472=2^B t con t positivo, **ninguno de los siete saltos se reúne con y con los dos relojes ≤B**. Lean certifica la barrera equilibrada y el tramo i+33,j+33≤B en [BarreraOnce](BarreraOnce.lean) y [EsperaOnce](EsperaOnce.lean). Para los 33 pasos finales se usa la [prueba escrita con cálculo exhaustivo](FUEGO_ONCE.md#términos-independientes-distintos) con el corte subido a 8192. En 176 los caminos ya están en ciclos y las parejas difieren en sitio o peso ajustado. El máximo de las magnitudes es 2 538 411 328, menor que 3^21. Desde 8192 se verifica la desigualdad de crecimiento en once posiciones consecutivas y se prolonga por los períodos. Quedan 3 214 000 parejas de relojes con al menos un peso menor que 21. La única excepción positiva es d=1, i=1, j=9, y=40, con T(40)=T^9(362)=20. Su resto módulo 15 es 10. [Datos exactos](evidencia_retirar_fases.txt).

## Reproducción y límite

Desde este directorio, `sh comprobar_ocho.sh` regenera las tablas auxiliares en un directorio vacío, compila con Lean, imprime los axiomas y compara las salidas. Para el control de esta nota basta ejecutar

```sh
python3 -B retirar_fases.py --alturas 0 1 15 18 52 53 54 55 85 132 512 5082 --copias 0 1 19 4097 --profundidades 0 1 2 7 23 65 --corte 8192
```

Los 624 ejemplos y las 936 cadenas contrastan las identidades a alturas elegidas. La prueba universal de los traslados y la profundidad está en Lean. El barrido de los desfases de −472 forma parte de una prueba finita justificada por el corte. Sigue pendiente demostrar acierto en cada entero conservado. La [continuación en −472](SALIDA_472.md) retira también esa clase desde altura 53 y encuentra un representante menor para los ejemplos.
