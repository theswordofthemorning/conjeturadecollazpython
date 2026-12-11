# Vicuñas. El menor origen de una progresión junto a una rampa larga

Sea T el atajo positivo y A la progresión 3 mod 24. Dados los relojes H,D, se buscan todos los a∈A para los que Tʰ(a)=Tʲ(x) con h≤D, j≤H. En ciertas clases de x, incluso admitiendo **todas** las palabras de esos relojes, el menor a es aproximadamente 38 veces x. Más precisamente, para H≥1 y D≥11 fijos y todo x suficientemente grande que cumpla

    x ≡ −1 mod 2^(H+3),       x ≡ 2426 mod 3^(D+1),

el menor vale **92019+(1024/27)(x−2426)**. El visitante llega en 11 pasos al sitio 1 de x. En particular, ningún factor inferior a 1024/27≈37,926 puede garantizar un visitante de A para cada x con dos plazos uniformes finitos. Si los plazos son menores se pueden ampliar a 1 y 11 para aplicar la obstrucción. La [cota superior 90](VISITA_DESDE_UNA_PROGRESION.md) permanece válida con sus propios plazos. Se mejora la obstrucción 64/9 de la referencia diádica 1/2.

## Dos órbitas enteras para una palabra de cualquier longitud

La [cobertura ternaria completa](COBERTURA_TERNARIA_ADAPTATIVA.md) da la cota superior más precisa de 64x+35 y, simultáneamente, un origen menor que 65x.

Fije un entero de referencia z≥1 coprimo con tres. Tome x≡z mod 3^(D+1) y el mismo resto binario −1. La órbita de x sigue sólo pasos impares hasta H. En el cálculo de los inversos sustituya x por z, manteniendo las mismas paridades. El sitio de referencia es yⱼ=(3/2)ʲ(z+1)−1. La legalidad ternaria se conserva porque invertir h≤D pasos consume a lo sumo D trits. Las referencias intermedias tienen denominador potencia de dos.

Si h<j, se puede invertir la misma palabra también desde −1. La diferencia tras las inversiones sigue siendo diádica y múltiplo de tres en los enteros ternarios, pues quedan al menos j−h trits. Desde −1 todos los inversos de esa palabra son enteros negativos. Su origen c es 0 mod 3 y 3 mod 8. El resto binario se conserva porque el sitio físico j es −1 mod 8 y cada inversa conserva congruencias módulo ocho. Así c≤−21. Si la palabra tiene v pares, |c|≤2ᵛ, ya que una duplicación multiplica la magnitud por dos y una inversión impar desde un entero negativo la conserva o la reduce. Se sigue v≥5. La pendiente R del origen respecto de x es (3/2)^(j−h)3ᵛ>90. Este caso no puede mejorar el certificado conocido.

Si h≥j, corte después de las primeras j inversiones desde el sitio de referencia. El resultado b es un entero y b≥z. En efecto, mientras no se hayan invertido los j pasos, la rama (2y−1)/3 es la más pequeña y tomarla j veces da z. Enderezar el orden del camino deja un tramo que parte de un entero positivo a₀ divisible por tres y llega físicamente a b en t=h−j pasos con s salidas impares. El otro tramo tiene j salidas y v de ellas son pares. Al invertirlo desde −1, en vez de yⱼ, se llega a

    −d = b − (z+1)3ᵛ,         1≤d≤2ᵛ,         R=2ᵗ·3^(v−s).

Después de k≤j inversiones la diferencia es (3/2)^(j−k)(z+1)3^(pares ya invertidos). Es diádica. La referencia desde −1, que sólo podría introducir denominadores potencias de tres, es también diádica, luego es entera en cada paso. Recorre una trayectoria negativa hasta −1. Una vez allí, las salidas adicionales son impares y no cambian R ni el origen. La [identidad afín en Lean](VicunasCorteDeConfluencia.lean) formaliza la diferencia entre los dos destinos de una palabra compartida.

Recíprocamente, escoja un a₀ positivo divisible por tres, sus primeros t pasos hasta b y un v tal que d=(z+1)3ᵛ−b esté entre 1 y 2ᵛ. Si −d llega a −1 con exactamente v salidas pares, concatene las dos palabras. Las primeras tres letras deben ser impar, impar, par para que el origen físico sea 3 mod 8. Si el encuentro ocurre antes de tres pasos, complete esas letras con la continuación impar del candidato. Para relojes que incluyen la cita, la clase ternaria da un origen entero divisible por tres y la clase binaria le da las paridades requeridas. Su valor es exactamente a₀+R(x−z). Toda inversión legal desde un entero positivo da otro entero positivo.

## Cómo se certifica el mínimo

Como toda corrección directa es no negativa y yⱼ<(3/2)ʲ(z+1), se cumple a₀<(z+1)R. Basta por tanto considerar a₀<90(z+1), bajando el techo cada vez que aparece una fuente más barata. A b fijo los intervalos [(z+1)3ᵛ−2ᵛ,(z+1)3ᵛ−1] son disjuntos. Sólo puede servir la primera potencia que cumple (z+1)3ᵛ>b. Para probar la llegada negativa se avanza hasta −1 o hasta agotar v. Una racha impar infinita en un entero negativo sólo puede empezar en −1, por la divisibilidad de su diferencia con −1 por potencias de dos.

En el tramo positivo se descarta un prefijo incompatible con las tres paridades iniciales. Si se repite un estado después de fijarlas, una vuelta completa tiene ganancia directa estrictamente menor que uno por su corrección aditiva positiva. Repetirla empeora R. El cálculo requiere certificar los tiempos de los orígenes positivos que efectivamente examina. Un plazo agotado aborta el certificado. En las ocho referencias de la tabla se completaron todos los recorridos necesarios. El menor R se desempata por menor a₀. A relojes fijos hay finitas palabras, de modo que para x suficientemente grande ese orden coincide con el orden de sus orígenes.

| z | R mínimo | a₀ | Pasos del visitante h | Sitio j |
|---:|---:|---:|---:|---:|
| 1 | 8/3 | 3 | 4 | 1 |
| 7 | 64/9 | 51 | 7 | 1 |
| 43 | 2048/243 | 363 | 12 | 1 |
| 104 | 512/27 | 1971 | 9 | 0 |
| 482 | 131072/6561 | 9627 | 17 | 0 |
| 563 | 16384/729 | 12651 | 14 | 0 |
| 1292 | 4294967296/129140163 | 42963 | 32 | 0 |
| 2426 | 1024/27 | 92019 | 11 | 1 |

En z=2426 la órbita de 92019 llega a b=7279 tras diez pasos. Su pareja firmada es −2 y llega a −1 en uno. El programa coteja cada fórmula mediante recorrido directo y, en otro cálculo, reconstruye todos los visitantes de un representante con dos pasos adicionales de presupuesto y un sitio adicional del candidato. La prueba del mínimo admite relojes fijos arbitrariamente mayores. [Código](cotejar_coste_de_confluencia.py) y [evidencia](evidencia_coste_de_confluencia.txt).
