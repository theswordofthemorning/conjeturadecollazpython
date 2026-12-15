# Tritonas · Sustitución de toda mejora directa hasta peso 38

14 de diciembre de 2026 · [Peso efectivo](PESO_POTENCIAS.md) · [Término intermedio](PREFIJO_PESO.md) · [Recorrido](RECORRIDO.md)

**Resultado.** Para todo k≥1, cada mejora directa de peso efectivo g≤38 admite una cruzada del mismo defecto, de peso efectivo a lo sumo 36, que llega entre seis y trece pasos antes. Así, permitir el orden directo hasta 38 junto al cruzado hasta 36 sigue dando exactamente las [2396 clases](PESO_POTENCIAS.md#certificados-de-suficiencia). Las mejoras cruzadas de pesos 37 y 38 quedan fuera de esta clasificación.

Se usa T en positivos, n/2 en los pares y (3n+1)/2 en los impares, incluso después de 1. Sean H=2k+1 y z positivo con 3∣z+1. Una mejora directa da Tʲz=1 y Tʲ(3z+2)=1+3^(k+1) a fecha j<H o j=H con z<2ᴴ. Se corta el segundo camino al consumir el último impar que deja k+1 impares por delante. Si el prefijo hasta el corte tiene t pasos y r entradas impares, entonces g=r+1 y d=2k−j+t. En orden cruzado se invierten los sitios finales y se cuenta g=r en el camino que parte de z. Se permite cualquier d.

## Separación y agotamiento

El [argumento del margen](PESO_POTENCIAS.md#separación-en-el-camino-que-llega-a-uno) conserva el margen 2⁻²⁴ con D≤38. [El cálculo ampliado](evidencia_margen_38.txt) recorre 372656 sitios y alcanza profundidad 78. Hay 29 cortes inferiores y 92769 superiores. El segundo recorrido recupera las mismas 92798 raíces y entradas tras impar. [MargenTreintaOcho.lean](MargenTreintaOcho.lean) cierra las 38 raíces y [ProporcionalPeso.lean](ProporcionalPeso.lean) lleva el resultado al corte. En particular p=D=g en el orden directo estudiado.

En la [enumeración de prefijos](PESO_POTENCIAS.md#de-los-prefijos-a-las-clases) basta r≤37 y por tanto w≤3276246. Tras los filtros quedan 1175 orígenes. [El control](control_orden_directo.py) compara los conjuntos de patrones obtenidos desde el corte y desde el inicio. Para cada patrón se exige que C=c+2·3ʳ sea el término aditivo de una palabra de peso g. Se obtiene una sola clase de k módulo 3ᵍ porque 3ᵍz=2ʲ−C y z≡2 módulo tres.

| Tope g | Patrones del peso indicado | Clases nuevas | Acumuladas | Densidad en k | Menor k |
|---:|---:|---:|---:|---:|---:|
| 35 | 0 | 0 | 0 | 0 | — |
| 36 | 28 | 27 | 27 | 1/3³³ | 6420593630678144 |
| 37 | 214 | 173 | 200 | 254/3³⁷ | 2714553252974462 |
| 38 | 930 | 630 | 830 | 464/3³⁷ | 688446723472668 |

Sólo se retienen las clases nuevas que no están contenidas en las anteriores. Expandiéndolas todas a módulo 3³⁸ se cuentan 1392 restos distintos. La unión de los patrones antes de eliminar solapamientos da los mismos restos. La densidad tiene denominador reducido 3³⁷, pero el período mínimo es **3³⁸**. Se comprueba que trasladar por 3³⁷ no preserva la unión. Si hubiera un período menor, incluso final, su máximo común divisor con 3³⁸ también sería período de la unión de restos y dividiría 3³⁷.

La suficiencia se prueba con [CertificaDirecto.lean](CertificaDirecto.lean) y las 830 filas generadas. En los [certificados cruzados](PESO_POTENCIAS.md#certificados-de-suficiencia) se usaba b=Tᴸ(3z₀+2). Aquí se toma b=Tᴸz₀ con peso g y se comprueba Tᵗ(3z₀+2)=w+2^(L−t)b con peso g−1. Si 2^(j−L)=b+3^(g+1)a, levantar z₀ por 3·2ᴸa da el corte y la llegada. La pendiente asegura z<2ᴴ en caso de empate. Se comprueba cada progresión desde el menor resto, para todo incremento natural. El menor exponente directo bajo esta cota es **1376893446945337**.

## Reducción de todo testigo

Para la necesidad se vuelven a tomar los 1172 patrones, incluidas las clases superpuestas. El menor t es 44. Para cualquier longitud L≤13, el resto de z se conoce por

    z ≡ −C·3^(−g)  (mod 2ᴸ),    z ≡ 2  (mod 3).

Un primer grupo presenta a fecha L los sitios (3y+2,y). En el segundo se obtiene (9y+8,y), con 4∣y. En este último grupo se usan dos bits adicionales de z para asegurar la divisibilidad. La [evidencia](evidencia_orden_directo.txt) cuenta el primer intercambio admisible hallado en los trece pasos o el tramo de razón nueve usado en su lugar.

| L | Intercambio ordinario | Término intermedio |
|---:|---:|---:|
| 6 | 686 | 0 |
| 7 | 232 | 0 |
| 8 | 112 | 0 |
| 9 | 87 | 0 |
| 10 | 28 | 0 |
| 11 | 9 | 3 |
| 12 | 12 | 1 |
| 13 | 2 | 0 |

Los cuatro patrones de la última columna son los de [las familias sin intercambio ordinario](PREFIJO_PESO.md#cuatro-familias-sin-intercambio-ordinario). El control binario distingue 24 prefijos. Cada fila de [RutasDirectas.lean](RutasDirectas.lean) da L, un representante z₀, el peso q de 3z₀+2 hasta L y un factor m que vale 1 o 4. Cualquier origen de la fila es z=z₀+3·2ᴸ·m·n, n≥0. El control comprueba 0<z₀<3·2ᴸ·m y las dos congruencias que fijan la fila.

En todas las filas y es positivo, 3∣y+1 y q≥1. En las ordinarias el primer camino consume q+2 impares. En las otras consume q+3 y se reemplaza 9y+8 por 3y+2 mediante [la reunión en dos pasos](PREFIJO_PESO.md#la-pareja-de-razón-nueve), que añade un impar en el camino hacia 1. En ambos casos el nuevo origen es y. El camino de la cola pierde L pasos y q impares. La fecha disminuye en L, el corte sigue al mismo impar y el nuevo peso efectivo es

    g' = g−q−1 ≤ 36.

[ReduceDirecto.lean](ReduceDirecto.lean) demuestra la reducción para toda la clase de cada prefijo. Por separado se reconstruye el patrón cruzado desde c. Si A es el término aditivo de los L pasos desde 3z+2, entonces c'=(c−3^(r−q)A)/2ᴸ. Se comprueban su integridad, la palabra del otro lado y la inclusión entre clases de k.

## Exclusión sin tope de peso

**Ningún H impar entre 3 y 269 admite mejora.** Para d≤36 se tiene g≤d+2≤38. En orden directo se acaba de probar que se puede pasar al cruzado con g≤36. En el cruzado r≤t≤d+1≤37. La única posibilidad por encima de 36 sería r=t=37. Es proporcional porque D=r−1≤38, y la [cota de w](POTENCIAS.md#por-qué-hacen-falta-diez-factores-de-dos) con r=t da w≤1, imposible. Así basta la clasificación hasta 36, cuyo menor k es 2034960286961.

Para d≥37, el primer entero w con exceso de impares d+2 y w+2ᵈ≡2 módulo tres es 150015, con d=37. [Los excesos](control_margen_peso.py) se comprobaron de dos maneras en todo el intervalo hasta ese valor. La pendiente exige w≤4ᵏ/(3^(k+1)·2³⁷), que hasta k=134 da a lo sumo 133831. En k=135 la cota pasa a 178442. La exclusión es incondicional respecto del peso y usa prueba escrita, cálculo entero y las formalizaciones indicadas. No determina la primera mejora sin restricciones.

## Comprobaciones

Tras [compilar los módulos del prefijo](PREFIJO_PESO.md#verificación) con el mismo directorio temporal en `LEAN_PATH`,

```bash
set -eo pipefail
python3 -B control_margen_peso.py --peso 38 --bits 24 | diff -u evidencia_margen_38.txt -
python3 -B control_orden_directo.py --peso 38 --salida "$LEAN_PATH/OrdenDirecto.lean" \
    --rutas "$LEAN_PATH/RutasDirectas.lean" | diff -u evidencia_orden_directo.txt -
cmp RutasDirectas.lean "$LEAN_PATH/RutasDirectas.lean"
for f in CertificaDirecto ReduceDirecto RutasDirectas
do
    lean -R .. -o "$LEAN_PATH/$f.olean" "$f.lean"
done
lean -j 2 "$LEAN_PATH/OrdenDirecto.lean"
```

Con Lean 4.32.2 se verificaron las 830 progresiones completas y la sustitución de los patrones en las 24 clases de prefijo. Las consultas de axiomas usan en conjunto propext, Classical.choice y Quot.sound. El agotamiento de los patrones, su asignación a las 24 clases, los períodos mínimos y los extremos de w son escritos y computacionales. El control del margen se incluye en la suite de variaciones. El barrido completo y la fuente generada se cotejan por separado mediante la salida y su SHA-256.
