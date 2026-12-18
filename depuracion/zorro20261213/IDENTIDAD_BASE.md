# Ratón y Vicuñas · Encontrarse con 212383

## C276. Cambiar la meta al fijar la base

El único padre estudiado aquí es n(t) = 212383 + 589824 t con t entero
no negativo. El objetivo es demostrar n(t) ∼ 212383 para cada t. La
igualdad identitaria ∼ de [Ratón](../raton20261212/Contraofensiva.lean)
admite dos tiempos distintos. Usamos T en positivos, incluso después de
1. Cada paso de T representa un paso clásico en el par y dos en el impar.
Para esta pregunta un descenso por sí solo es insuficiente. Busco primero
certificados que lleven exactamente al número base, luego qué t faltan.

## B267. Una igualdad que llega exactamente al origen

Escribir X(t)=574085+1594323t. El mismo prefijo de 16 entradas, de
peso 11, da T¹⁶(n(t))=X(t). Usar la idea de
[las citas con potencias](../revision20261210/CITAS_EN_POTENCIAS_DE_DOS.md)
de Vicuñas con la base misma como factor impar. Para cada u natural,

    k = 130837 + 1062882 u
    t = (212383·2ᵏ−574085)/1594323
    T^(16+k)(n(t)) = 212383.

En efecto, 212383·2^130837 da resto 574085 y 2^1062882 da resto 1
módulo 1594323. La primera igualdad fija el resto para todos esos
exponentes. Al llegar al paso 16 quedan k mitades. Los índices crecen
estrictamente y la base llega a 1 en 204 pasos clásicos. Son todos los
exponentes no negativos posibles para este itinerario, ya que el período
es 2·3¹² y ninguna de sus divisiones por 2 o 3 da resto 1.

### Por qué el objetivo equivale a Collatz

Para cualquier y positivo coprimo con 3 hay 0 ≤ j < 1062882 tal que
2ʲy ≡ 574085 (mod 1594323). Al levantar la congruencia de d=3ᵃ a
3d se conserva el exponente o se le añade p=2·3^(a−1) una o dos veces.
La congruencia 2ᵖ ≡ d+1 (mod 3d) se verifica para a de 1 a 12. Al
multiplicar por 2ᵖ se añade 2d módulo 3d, porque el valor que se levanta
es 2 módulo 3. Los tres candidatos cubren las tres cifras.

Se obtiene y tras 16+j aplicaciones de T desde el t igual al cociente
de 2ʲy por 1594323. Cualquier entero positivo alcanza una unidad al
dividir hasta impar y seguir su paso. Así *cada* identidad del mapa
clásico tiene al menos un miembro en este padre. Si todos los miembros
comparten futuro con la base se llega a 1 desde todo positivo. El recíproco
usa 1 como punto común. La idea de suficiencia está ya en
[una progresión](../revision20261210/UNA_PROGRESION_SUFICIENTE.md)
y en [la lectura previa de Ratón](../raton20261212/LECTURA_INTERNA.md).
El resultado para este padre tiene [prueba en Lean](IdentidadBase.lean),
incluidos los cuantificadores en `objetivo`. La equivalencia no concede su
hipótesis.

## A266. Dos mínimos distintos para pasar por la propia base

Entre los t>0 con algún impacto en 212383, el menor parámetro es 88024.
El menor plazo sobre todos los parámetros positivos es 60. Los certificados
son

| t | n(t) | Pasos T al propio 212383 |
|---:|---:|---:|
| 88024 | 51918880159 | 197 |
| 143220 | 84474805663 | 82 |
| 13229067 | 7802821426591 | 60 |

Para el primer mínimo, cada origen con 0<t<88024 llegó a 1 sin visitar la
base. Desde 1 sólo se repiten 1 y 2 en T. Para el segundo, antes del paso
16 cada posición es creciente en t y en t=1 supera la base. Retroceder
entonces desde 212383 hasta el primer valor X(t). Se incluyen siempre 2y
y además (2y−1)/3 si y ≡ 2,8 (mod 9). Sólo se necesitan unidades, pues
todos los X(t) lo son y el avance las conserva. En profundidad 44 aparecen
326704 unidades y por primera vez una del resto pedido. Las reuniones con
otros puntos del recorrido de la base pueden ser anteriores.

[Control](control_identidad_base.py) con
`python3 -B control_identidad_base.py --reloj` y
[datos](evidencia_identidad_base.txt). [Lean 4.32.2](evidencia_lean_identidad_base.txt)
comprueba las igualdades explícitas, el crecimiento, la llegada y la
equivalencia. Los mínimos son del recuento independiente. La progresión
de exponentes es infinita, de densidad nula en t. Se mantienen 6800
padres abiertos. Falta pasar de construir miembros en la identidad
de la base a demostrar que ningún miembro queda fuera.
