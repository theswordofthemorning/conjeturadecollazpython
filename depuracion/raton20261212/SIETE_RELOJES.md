# Siete candidatos para una reunión con relojes independientes

[Comparación de las 96 filas](DIFERENCIAS_FILAS.md) · [Salto de 13](SaltoTrece.lean) · [Bloques](BloquesTrece.lean) · [Criterio y caso del 89](SieteRelojes.lean) · [Coste del desfase](COSTE_DESFASE.md) · [Controles](evidencia_siete_relojes.txt)

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos. Escribimos x∼y si Tⁱ(x)=Tʲ(y) con i,j≥0 independientes. Esta relación de equivalencia expresa la identidad que interesa para el futuro de Collatz. Poner R(x)=9x+2. Probar la siguiente regla sería suficiente y necesario para Collatz.

> Para cada x positivo congruente con 2 módulo 3, al menos uno de R(x), R²(x), …, R⁷(x) comparte futuro con x.

Se puede escoger un salto diferente para cada x. Los siete candidatos son mayores. La demostración convierte las reuniones con esos mayores en un descenso. **La equivalencia está formalizada. La existencia del salto para cada x sigue abierta.**

## Una V que exige los dos relojes

Desde x=89 los siete candidatos llegan a su trayectoria. En la primera columna se cuenta el número de aplicaciones de R. Los dos relojes cuentan pasos de T.

| d | Rᵈ(89) | Reloj de 89 | Reloj del candidato | Sitio común |
|---:|---:|---:|---:|---:|
| 1 | 803 | 18 | 13 | 8 |
| 2 | 7229 | 15 | 72 | 20 |
| 3 | 65063 | 12 | 23 | 17 |
| 4 | 585569 | 15 | 118 | 20 |
| 5 | 5270123 | 15 | 118 | 20 |
| 6 | 47431109 | 18 | 97 | 8 |
| 7 | 426879983 | 0 | 149 | 89 |

Al paso 170, 89 está en 2 y los siete candidatos en 1. Una coincidencia sincrónica anterior habría persistido. Las dos fases del ciclo impiden también toda coincidencia sincrónica posterior. Lean comprueba los siete encuentros, la imposibilidad a reloj común y el regreso del séptimo a 89. El [programa](siete_relojes.py) calcula la tabla tomando el primer sitio de la órbita de 89 presente en la otra y su primera aparición en ella.

## 1. Qué permite el salto de trece

La [construcción anterior](DIFERENCIAS_FILAS.md) elige un menor de la misma fila cuando después del quinto sitio hay al menos 19 entradas impares. Tras los cortes, quedan 3⁶m−1 y 3¹⁹m−1. **Todavía hay que reunirlos.** En esta nota ampliamos la pregunta a la regla

    para todo n≡3 mod 4,     3n−1 ∼ 3^14 n−1.                       (A)

La intersección exacta con aquella comparación se obtiene tomando n=3⁵m, m≡1 mod 4. Los demás parámetros de (A) tienen exponente de tres en n entre 0 y 4. El corte previo por sí solo no implica (A).

Para w≡3 mod 4, w−1 y 3w−1 se reúnen en dos pasos. Si w=4c+3, ambos llegan a 3c+2. Esta [pareja de cimas](../revision20261210/PAREJAS_DE_CIMAS.md) se utiliza varias veces.

Queremos 3n−1∼9n−1. Para n≡1 mod 4 basta esa pareja con w=3n. Para n≡3 mod 4, suponiendo (A), se tiene

    3n−1 ∼ 3^14 n−1 ∼ 3^15 n−1.

Así se puede multiplicar n por 3¹⁴ conservando la identidad de 3n−1. Se conserva también la de 9n−1. En efecto, primero se pasa de 9n−1 a 27n−1 por la pareja de dos pasos. Se aplica la cadena anterior a 9n y se vuelve por la pareja al otro extremo. Esto permite reemplazar n sucesivamente por 3¹⁴n en la pregunta de vecindad, conservando n≡3 mod 4.

Basta que w=3n caiga en una de dos progresiones para tener w−1∼3w−1. Las cifras se verifican aplicando T y contando impares.

| w | Pasos de ambos | Sitio | Impares respectivos |
|---|---:|---:|---:|
| 185+256t | 8 | 20+27t | 3 y 2 |
| 237+512t | 9 | 38+81t | 4 y 3 |

Multiplicar por 3¹⁴ equivale a multiplicar por 377 módulo 512. Cada uno de los 128 residuos de w≡1 mod 4 entra en una de las dos progresiones en a lo sumo 63 repeticiones. Lean verifica la tabla finita y el transporte de la reunión por toda la progresión.

Para n par escribir n=2ᵏv con v impar. Tras k salidas impares los dos sitios son 3(3ᵏv)−1 y 9(3ᵏv)−1. Ya está probada la vecindad para ese argumento impar. Finalmente,

    T²(4n−1)=9n−1,     T(2n−1)=3n−1.

Cada 4n−1 se reúne con el menor 2n−1. Los pares descienden en un paso y los 1 módulo 4 mayores que uno en dos. La inducción fuerte da Collatz. La implicación inversa de Collatz a (A) se obtiene reuniendo en uno. Es el teorema `SaltoTrece.equivalencia`.

## 2. Permitir que cada miembro elija su salto

Cambiar a w=4x+1. La restricción x≡2 mod 3 equivale a w≡9 mod 12. Para d≥0,

    4Rᵈ(x)+1=9ᵈw.

Los dos pasos iniciales desde w−1 y 9ᵈw−1 son divisiones por dos. Por tanto la regla de los siete candidatos equivale a que para cada w≡9 mod 12 exista d entre 1 y 7 con w−1∼9ᵈw−1.

### Dos bloques comprobados

En cada una de las dos progresiones de la tabla, para todo t≥0, los siete números 9ʲw−1 con 0≤j≤6 llegan juntos al sitio indicado.

| w | Pasos | Sitio | Impares del camino j |
|---|---:|---:|---:|
| 1161934272546705 + 2⁵¹t | 51 | 437203017812 + 3²⁵t | 25−2j |
| 10167968363022992782821 + 2⁷⁷t | 77 | 818040318108612299 + 3⁴⁰t | 40−2j |

Lean comprueba los catorce recorridos base. Al sumar 2ʰt al parámetro w, el sitio de llegada en la rama j cambia en 3^(impares)9ʲt, independiente de j. Esto demuestra la afirmación para las progresiones enteras.

Para cada w≡1 mod 4, alguno de 9ⁱw, i≥0, cae en una de ellas. Los dos residuos iniciales son 1 y 5 módulo 8. La identidad

    9^(2ᵏ) = 1 + 2^(k+3) · impar

se demuestra elevando al cuadrado. Una vez elegidos los primeros k+3 bits del representante, multiplicar por 9^(2ᵏ) cambia precisamente el siguiente y conserva los anteriores. Se llega así al residuo deseado. Ambos representantes están entre cero y su módulo, luego t es no negativo. Este bloque existe **sin asumir (A) ni Collatz**.

### Propagar hacia atrás

Si ya están unidos los siete miembros que empiezan en 9w, la regla para w lo une a uno de ellos. Así quedan unidos los siete que empiezan en w. El resto 9 mod 12 se conserva al multiplicar por nueve. Partiendo del bloque anterior y retrocediendo se obtiene en particular w−1∼9w−1 para todo w≡9 mod 12.

Al repetir siete veces esta última unión para w=3n, n≡3 mod 4, resulta 3n−1∼3¹⁵n−1. La pareja de dos pasos une 3¹⁵n−1 con 3¹⁴n−1. Es (A), y ya se ha demostrado la reducción a un menor. Los teoremas `BloquesTrece.equivalencia` y `SieteRelojes.equivalencia` completan las dos direcciones.

## 3. Bloques de longitud arbitraria

La [cota de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) permite ir más lejos. Para cualquier w≡1 mod 4 y todo intervalo de M índices i consecutivos, M suficientemente grande, existe dentro del intervalo un tramo de al menos c√log M miembros consecutivos de 9ⁱw−1 que se reúnen con el mismo reloj y con pesos ajustados. La constante c>0 es absoluta. No se exige que w sea aleatorio.

En efecto, para h≥3 los residuos de 9ⁱw en un período de 2^(h−3) índices recorren una vez la clase w módulo 8 en el módulo 2ʰ, por la identidad de las potencias de nueve. El par vecino es y,9y+8 con y=9ⁱw−1. Se pregunta por la igualdad de sitios en h pasos con dos impares más en el camino de y. La traslación binaria prueba que esta pregunta depende sólo de y módulo 2ʰ. Cigarras, con diferencia inicial 2 y aditivo 8, acota la fracción de fallos por C/√h en todos los residuos y por 8C/√h al retener la clase indicada.

Elegir el mayor h tal que 2^(h−3)≤M. Dentro de un período hay a lo sumo 8C·2^(h−3)/√h aristas fallidas. Al separar el período en esas aristas quedan a lo sumo una más que ese número de piezas. La más larga tiene longitud al menos c√log M. Esto también prueba que en cualquier intervalo de M índices la proporción de cambios de identidad es O(1/√log M), cubriendo el intervalo con dos períodos. Los acuerdos físicos pueden ser más numerosos.

**Consecuencia escrita.** Para cualquier D fijo positivo, permitir a cada x elegir d entre 1 y D da otra equivalencia con Collatz. Basta retroceder desde un bloque de longitud al menos max(2,D). También basta que para cada x≡2 mod 3 exista algún d(x) positivo con x∼R^{d(x)}(x) y que

    d(x) = o(√log log x)    cuando x→∞ en esa fila.

Para verlo, fijar una escalera xᵢ=Rⁱ(x). Para todo i≤2M, log log xᵢ≤log M+Oₓ(1) una vez omitidos los valores pequeños. Por la hipótesis, el máximo de los saltos elegidos hasta 2M es o(√log M), incluidos los primeros saltos fijos. Un bloque en [M,2M) supera ese máximo para M grande. Desde el índice anterior al bloque se puede retroceder uno a uno hasta el inicio. Se obtiene x∼R(x) para todo x de la fila. La vuelta usa d(x)=1 si todos llegan a 1. La existencia de saltos con ese crecimiento para cada x queda abierta.

Esta parte usa la cota de Cigarras y prueba escrita. El caso D=7 tiene una formalización independiente sin estimaciones de densidad.

## Reproducción

Preparar el entorno del [mapa de familias](MAPA_FAMILIAS.md#reproducción). En este directorio, con Lean 4.32.2 y LEAN_PATH apuntando a los objetos compilados, ejecutar

```sh
for modulo in UnPasoMas InicioTernario DiferenciaTrece DesfaseTrece SaltoTrece BloquesTrece SieteRelojes CosteDesfase
do
    lean -o "$LEAN_PATH/$modulo.olean" "$modulo.lean" || exit 1
done
python3 -B siete_relojes.py 9998 1024 485
```

Los `#print axioms` de los criterios, del bloque y de las desigualdades muestran sólo propext, Classical.choice y Quot.sound. Para el 89 se usan propext y Quot.sound, y para el regreso del séptimo candidato no se requieren axiomas. El [programa](siete_relojes.py) y su [salida](evidencia_siete_relojes.txt) conservan los controles enteros.
