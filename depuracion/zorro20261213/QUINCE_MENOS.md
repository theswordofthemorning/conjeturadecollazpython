# Ratón y Leonas · Quince restos menos al mismo módulo

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Ratón](../raton20261212/RATON.md) · [Tres cimas](TRES_CIMAS.md) · [Tablero en SQLite](VARIACIONES.md) · [Datos](evidencia_cortes.txt)

**Resultado en Lean.** De las 6815 clases pendientes del [certificado original](../raton20261212/Contraofensiva.lean) módulo 589824 quedan 6800. La cobertura pasa del 98,84457 % al 98,84711 % de los restos. Cada clase comprende infinitos positivos. Sigue abierto demostrar la existencia de un menor para todos los n≥2 de las clases restantes.

El atajo T divide por dos en el par y da (3n+1)/2 en el impar. Los relojes empiezan en cero y continúan después de 1. Escribimos n∼m si sus caminos clásicos tienen un punto común, a tiempos posiblemente distintos. Un encuentro de T certifica n∼m porque cada paso de T son uno o dos pasos clásicos.

## Las tres familias

Sea n=65536t+r con t natural, incluido cero. Tras 16 pasos el centro vale 3a−1. En cada fila hay un visitante izquierdo l y uno derecho d con 0<l,d<n. Después de i pasos desde l y 14 desde d, se llega a a−1 y 9a−1 respectivamente.

| r | a | l | i | d=(n−3)/4 |
|---:|---:|---:|---:|---:|
| 39423 | 59049t+35522 | 59049t+35521 | 0 | 16384t+9855 |
| 52223 | 59049t+47055 | 34992t+27883 | 4 | 16384t+13055 |
| 59135 | 59049t+53283 | 39366t+35521 | 1 | 16384t+14783 |

Para comprobar cada igualdad se usa Tʲ(q+2ʲv)=Tʲ(q)+3ʷv, donde w cuenta los impares de los primeros j pasos desde q. Se obtiene por inducción porque los dos orígenes mantienen las mismas paridades durante j pasos. Los pesos en el centro son 11, los de la izquierda 0, 3 y 1, y los de la derecha 12. La comparación de pendientes y constantes da las dos desigualdades incluso en t=0.

Las tres cimas después de sumar uno son a, 3a, 9a. Al escribir a=2ˢq con q impar, tras s pasos impares comunes se llega a tres pares, y dos pasos después el centro coincide con alguno de los visitantes. Así existe m∈{l,d} con n∼m. El plazo s+2 de esta construcción es finito para cada n y no está acotado en ninguna de las filas, pues 59049 es impar y se puede imponer cualquier valoración s por congruencia. Se decide la existencia con 16 cifras iniciales.

El árbol original deja 1363 restos binarios de 16 cifras, cada uno combinado con los cinco restos 0, 1, 3, 6 y 7 módulo 9. Las tres filas eliminan por tanto 15 de los 6815 restos módulo 9·65536. [QuinceMenos.lean](QuinceMenos.lean) filtra directamente la lista de Ratón. El teorema `cuenta` comprueba su longitud y `reduccion` prueba que Collatz equivale a encontrar 0<m<n con n∼m para cada n≥2 cuyo resto siga en la lista. Los quince retirados están en [la salida del control](evidencia_cortes.txt).

## Qué cambia al mover un paso el corte

Llamemos x,y,z a los tres valores actuales con y en el centro. Cada paso de la tabla aplica T a los tres.

| Estado | Condición | Estado siguiente |
|---|---|---|
| D | x=y o z=y | D |
| C₂ | y=3x+2, z=3y+2 | C₂ si x es impar, C₁ si x es par |
| C₁ | y=3x+1, z=3y+1 | D |

En C₁, si x es impar coinciden T(x) y T(y). Si x es par, y es impar y coinciden T(y) y T(z). Es la fusión de [Leonas](../../cadenakc.lean) aplicada a uno u otro lado. C₂ no puede permanecer siempre en C₂ porque x+1 es positivo y pierde un factor dos en cada paso impar. [Conservacion.lean](Conservacion.lean) prueba que la disyunción se conserva durante cualquier número de pasos y que finalmente se llega a D.

Esto permite distinguir la existencia de la prueba de su reconocimiento en una fecha. Al pasar al corte siguiente, una búsqueda limitada a D y C₂ puede perder la pista durante un paso. En la primera fila, el hijo 104959 módulo 131072 corresponde a t impar. Entonces a es impar, x=a−1 es par y el siguiente estado es C₁. Los otros dos padres pierden el hijo con t par.

## Qué busca exactamente el control

Fijamos h≥16. Usamos sólo los descendientes de los 1363 restos binarios iniciales, con igual peso por resto módulo 2ʰ. La condición módulo 9 de Ratón da el mismo número de extensiones en todos. La búsqueda binaria pide que la solución funcione para **todo** b≥0 en n=2ʰb+r. No aprovecha restricciones ternarias. Para p impares en h pasos, el centro es Tʰ(n)=3ᵖb+y con y=Tʰ(r).

- F pide un menor afín que llegue al centro en alguno de sus propios pasos j entre 0 y h.
- C pide dos menores afines que lleguen a los vecinos de C₂, o de C₂ y C₁ en la segunda serie. Para c=1 o 2 se buscan (Tʰ(n)−c)/3 y 3Tʰ(n)+c. El visitante puede cambiar de un lado al otro. La conclusión de existencia vale en todo el resto, con el reloj posterior libre.

Se consideran m=Bb+q con 1≤B≤2ʰ y 0<q<r, de palabra de paridad fija durante j pasos. Para llegar a 3ˢb+v se exige Tʲ(q)=v y B=2ʲ3^(s−w), donde w es el peso en esos j pasos y w≤s. Esto es necesario por igualdad de coeficientes y suficiente por la identidad de elevación. Aquí y>2 y p≥1 en todos los cortes registrados.

El [control](control_cortes.py) recorre primero las antepasadas de cada destino. Tras j inversiones, la pendiente es 2ʲ3ᵉ y el valor en b=0 es u. Se puede duplicar u, o pasar a (2u−1)/3 si u≡2 mod 3 y e≥1, reduciendo e en uno. Si j+e>h ninguna extensión cabe, pues cada inversión aumenta j y disminuye e a lo sumo en uno. Si e=0 o 3 divide a u, sólo caben duplicaciones, que aumentan valor y pendiente. Basta el menor valor inicial admisible. La segunda cuenta recorre los orígenes q y sus iterados hacia adelante, cotejando los resultados clase por clase.

Al abrir una cifra se sustituye b=2b′+ε con ε∈{0,1}. El menor pasa a tener pendiente 2B y constante q+εB<r+ε2ʰ. La palabra fija se prolonga un paso pues 2ʲ divide B. La tabla anterior garantiza que F o C₂ o C₁ pasa a uno de esos tres estados en **cada** hijo. Esta traducción a la búsqueda afín es una deducción escrita. Lean comprueba las transiciones de valores.

## Tablero de recuentos exactos

| h | Total | F | C₂ | F∩C₂ | C₁ | F∩C₁ | F o C₂ | Las tres reglas | Hijos ya cubiertos que faltan sin C₁ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 1363 | 0 | 3 | 0 | 0 | 0 | 3 | 3 | 0 |
| 17 | 2726 | 227 | 16 | 12 | 3 | 0 | 231 | 234 | 3 de 6 |
| 18 | 5452 | 852 | 345 | 334 | 17 | 12 | 863 | 868 | 4 de 468 |

Los conteos se dividen por el total de cada fila para obtener los ángulos. C₁ y C₂ son disjuntos por el resto del centro módulo 3. En h=18 añadir C₁ recupera cuatro hijos de casos ya cubiertos y aporta uno nuevo, 244735 módulo 262144. Para n=262144b+244735 se tiene T¹⁸(n)=531441b+496150. Los vecinos C₁ son T²(78732b+73503) y T¹⁶((n−3)/4). Ambos orígenes son menores y positivos, y el centro se reúne con uno de ellos al paso 19. Con las tres reglas, sólo los tres padres iniciales tienen todos sus hijos cubiertos en ambos cortes. Crece la fracción de subclases tratables y permanece fijo el número de familias completas. Estos recuentos son finitos. La reducción a 6800 usa únicamente el corte 16.

El [intercambio de Tritonas y Leonas](INTERCAMBIOS.md) explica por qué las cuatro clases destacadas comparten visitante derecho y qué ocurre al cambiar la pregunta de inducción.

## Reproducción

Desde la raíz con Lean 4.32.2 y Python 3, en una carpeta temporal de compilación.

```bash
set -e
export LEAN_PATH="$(mktemp -d)"
cd depuracion/raton20261212
for i in Salidas PuenteFases Contraofensiva
do
    lean -o "$LEAN_PATH/$i.olean" "$i.lean"
done
cd ../zorro20261213
for i in Reinicios TresCimas QuinceMenos Conservacion
do
    lean -o "$LEAN_PATH/$i.olean" "$i.lean"
done
python3 -B control_cortes.py --hasta 18 --salida "$LEAN_PATH/cortes.jsonl"
cmp "$LEAN_PATH/cortes.jsonl" cortes_20261213.jsonl
```

Los diez controles `#print axioms` de los dos archivos nuevos no usan `sorryAx`. La longitud de la lista se verifica sin axiomas. El resto usa a lo sumo `propext`, `Classical.choice` y `Quot.sound`.
