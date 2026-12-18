# Perdices, Ratón y Leonas · Un representante por pendientes para cada clase sin repetición

18 de diciembre de 2026 · [Núcleo del orden](lean/Permanencia.lean) · [Reducción a los padres](lean/PesoPadres.lean) · [Axiomas](evidencia/axiomas_permanencia.txt)

Usamos positivos y T(n)=n/2 en los pares, T(n)=(3n+1)/2 en los impares. Se sigue tras 1. Dos puntos son de la misma clase si se encuentran con relojes independientes, incluidos cero. Los primeros j pasos desde n tienen peso wⱼ, el número de entradas impares, y precio λ(n,j)=3^wⱼ/2ʲ. Un **permanente** es un n>0 al que ningún m>0 mejora en ningún encuentro. A igualdad de sitio un precio mayor mejora al otro, y a igualdad de precios gana el origen numéricamente menor. Se incluye m=n con relojes distintos.

## C · Qué queda por excluir

Una clase de positivos contiene un permanente **si y sólo si** sus órbitas no tienen repeticiones. En tal caso hay exactamente uno, y su resto módulo 589824 figura entre los [6800](../padres_tres_20261215.txt). En Lean,

* `PesoPadres.uno_por_clase` da esa caracterización desde cualquier v>0.
* `PesoPadres.muro` identifica la ausencia de permanentes en los padres con el muro B, que pide algún k con 3^wₖ<2ᵏ para cada n≥2.
* `PesoPadres.dos_obligaciones` equivale la conjetura completa a excluir estos permanentes y excluir cada retorno de longitud positiva de un positivo que nunca pase por 1.

Un precio de una vuelta cerrada es estrictamente menor que uno. La parte aditiva de la vuelta es positiva porque contiene al menos un paso impar. Un permanente por tanto no puede situarse en un ciclo ni desembocar en uno. El argumento separa dos obligaciones distintas.

## B · La existencia del representante

Si se prolongan dos rutas tras su encuentro se multiplican ambos precios por el mismo factor positivo. Para encadenar dos comparaciones se avanza en cada encuentro el reloj del origen común en el otro. Esto prueba transitividad, incluso con desempates. En una clase sin repeticiones nadie se mejora a sí mismo. Allí todo par de puntos distintos es comparable y el sentido de la comparación es único.

Para ver que hay un primero, fijar v>0 de la clase. Si u mejora a v en y=Tⁱu=Tʲv, entonces

    u ≤ y/λ(u,i) ≤ y/λ(v,j) ≤ v exp(2¹⁰⁰).

La primera desigualdad viene del término aditivo no negativo. La segunda usa el precio. La tercera es [la cota formal de Perdices](../../perdices20261007/PerdicesColisiones.lean) para una trayectoria inyectiva. Aunque enorme, acota independientemente de ambos relojes el conjunto de posibles mejoras de v. Tomar el mejor entre ellos y v. Por transitividad, cualquier mejora ulterior habría pertenecido al mismo conjunto. La unicidad se sigue de comparar a los supuestos ganadores.

En sentido contrario, en cada sitio de un permanente se compara el precio con el del sitio como origen en fecha cero. Así λ≥1 a todas las fechas. [El argumento de la Casa](../../casa20261004/CasaRetrato.lean) da inyectividad. La existencia y unicidad están formalizadas sin suponer la conjetura ni apelar a una densidad.

## A · Por qué sirve la misma lista

Al ejecutar una forma afín por un tramo de paridades dadas, se transporta también su pendiente. Dos cantidades (x,a) e (y,b) se enlazan si se encuentran en un sitio con la misma pendiente transportada,

    a λ(x,i)=b λ(y,j).

Es una relación transitiva y simétrica. Si b>0 y a<b, el primer origen mejora al segundo. Cuando a=b sólo se requiere el desempate por valor. El paso impar clásico de x a 3x+1 da el enlace con pendiente 3a, ya que el sitio clásico par hace una división para coincidir con T(x). Esto permite leer en T el [árbol clásico de Ratón](../../raton20261212/Contraofensiva.lean).

Un permanente arranca en 3 o 7 módulo 12. Los pares y los de resto 1 módulo 4 pierden contra una caída del precio. Un n≡2 módulo 3 pierde con la preimagen (2n−1)/3. Las seis raíces módulo 36 llevan a las hojas abiertas del árbol original. Para retirar también las quince hojas de [Quince menos](../QUINCE_MENOS.md), se transportan las pendientes por los tres sitios. En la terna (u,3u+c,3(3u+c)+c), c=1,2, al menos uno de los lados se enlaza con el centro con pendientes proporcionales a 1,3,9. Para c=1 basta la paridad de u. Para c=2 se desciende en el exponente de dos de u+1. Las dos comparaciones disponibles en cada una de las quince hojas aseguran una mejora real de precio en la clase.

El modo `bash comprobar.sh permanencia` recompila en un temporal las dependencias clásicas y las 25 unidades previas de la cadena de Perdices antes de comprobar las pruebas con Lean 4.32.2 y Mathlib. El [control exterior independiente](CLASES.md) concuerda en los 6800 restos.

## Límite para la fase 3

Este representante minimiza la estatura de [Perdices](../../perdices20261007/PerdicesMinimos.lean), desempatando por entero. En efecto, la estatura H de un sitio de una órbita inyectiva cumple H(Tⁱx)=λ(x,i)H(x). Comparar dos orígenes que llegan al mismo y equivale a comparar H(y)/λ. No se ha probado que el representante de precio coincida siempre con el mínimo físico de la clase. Descartar a todos los permanentes de **un solo** padre no bastaría por sí mismo para retirar ese padre. El certificado de retiro sigue exigiendo un menor para cada miembro. Se preserva la distinción entre esa pregunta y la exclusión global de fugas.
