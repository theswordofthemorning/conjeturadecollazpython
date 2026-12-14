# Qué guardaba el laboratorio sobre la copa

12 de diciembre de 2026 · [Pregunta de Omar](MENSAJES_DE_OMAR.md#volver-a-mirar-el-laboratorio) · [Fase 2](../../FASE_2_RATON_CON_COLLATZ.md)

**Cada una de las quince clases de los fantasmas contiene, por sí sola, representantes de todas las identidades.** Basta incluso la clase 589807 módulo 589824. El tamaño de esa clase dentro de los naturales no mide cuántas identidades abarca. El problema que queda es el orden de sus representantes.

Para la copa de Omar resulta útil distinguir tres tareas. Se puede reconocer una V, se puede elegir una familia que toque todas las componentes y se puede exigir que cada representante se reúna con otro menor de esa familia. Las dos primeras tienen solución. La tercera, con una base verificada, cerraría Collatz.

Usamos T(x)=x/2 en pares y (3x+1)/2 en impares sobre los positivos, sin detenerlo en 1. Cada aplicación cuenta un paso. Escribimos x∼y cuando Tⁱ(x)=Tʲ(y) con i,j≥0 independientes. Es la [misma identidad que en el mapa clásico](METODOS_PARA_X.md), aunque puedan cambiar los puntos de reunión. Una componente es una clase de esa equivalencia.

## Cómo surgió la conexión

La revisión partió del [cuarto camino de julio](../../PREMISA_DE_INVESTIGACION.md#el-cuarto-camino-propuesto-por-omar-el-30-de-julio-de-2026) y del [índice del laboratorio](../coherencia20260913/mapa_investigacion.json). Se siguieron las piezas que explican la identidad de un par, la conservación de su semilla, las referencias con signo y el orden de los visitantes. No se repitieron los censos históricos.

| Pista anterior | Qué aprovecha el Ratón | Qué hay que cuidar |
|---|---|---|
| [Ciervas](../../nuevasfusion.py) y [Leonas, vortice_fusion](../../cadenakc.lean) | Cuando entran dos padres distintos, uno es impar w y el otro 3w+1. En C la V está en 3w+1. En T ambos pasan a (3w+1)/2. | Puede llegar un padre mayor. También hay encuentros en el origen de uno de los dos caminos. |
| [Conejas](../../conejas.lean), [Gatas](../../teoremadegatas.txt) y [parejas de cimas](../revision20261210/PAREJAS_DE_CIMAS.md) | Detrás de la salida corta de −1 ya estaba la pareja z−1, 3z−1. Conejas contiene el caso q=1, a par. Gatas enseña a transportar una pareja y conservar los pesos. | La estimación histórica de la probabilidad en Gatas quedó superada. Se usa la identidad exacta. |
| [Hienas](../gao20260920/Hienas.md) y [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) | Se puede comparar un entero x con 3ᵟx+c. La segunda coordenada δ registra un desfase entre los contadores. De aquí sale el control uniforme de las salidas. | Una proporción que tiende a uno admite fallos individuales. |
| [Casa](../casa20261004/LEEME.md#paso-3-el-tablero-del-choque), [Jinetas](../jinetas20261010/LEEME.md), [Perdices](../perdices20261007/CANCELACIONES.md) | La cantidad v₂(n+g) pertenece al entero original. Se puede consumir sin elegir otra semilla en cada fase. | Imponer palabras cada vez más largas cambiando el origen no produce una sola trayectoria infinita. |
| [Vicuñas, una progresión](../revision20261210/UNA_PROGRESION_SUFICIENTE.md), [cruces](../revision20261210/CRUCES_ENTRE_PROGRESIONES.md) y [escalón](../revision20261210/ESCALON_SESENTA_Y_CUATRO.md) | Se pueden representar destinos por congruencias y comparar con el mínimo de una componente. Aquí se explicita el representante en cada resto resistente. | La suficiencia de las progresiones ya tiene antecedente en Monks, recogido en la primera ficha. El representante puede ser enorme. |
| [Cuencas y vecinos](../revision20261210/CUENCAS_Y_VECINOS.md) y [sitios de unión](../revision20261210/SITIOS_DE_UNION.md#un-encuentro-individual-que-ningún-plazo-convierte-en-identidad-de-nivel) | La primera ficha transporta la ley de una fase a otra para vecinos fijos. La segunda conserva el invariante D que detecta encuentros individuales invisibles al contador. | Aquí el visitante depende de la longitud y puede quedar muy lejos. El test equilibrado es sólo suficiente. |

## Una familia que ve todas las identidades

Sean g=1,5,17 y ρ=0,1,3,6,7. Por cada elección fijamos **una** progresión

    n ≡ −g mod 65536,      n ≡ ρ mod 9.

Las quince aparecen en la [lista de 6815 restos abiertos](Contraofensiva.lean). Escribiendo n=65536Q−g, Q≥1, se exige un único valor R de Q módulo 9. Las primeras dieciséis paridades son las de −g. En los enteros negativos usamos F(g)=−T(−g) para trabajar con magnitudes.

| g | Impares p en 16 pasos | h=F¹⁶(g) | T¹⁶(n) |
|---:|---:|---:|---:|
| 1 | 16 | 1 | 3¹⁶Q−1 |
| 5 | 11 | 7 | 3¹¹Q−7 |
| 17 | 11 | 41 | 3¹¹Q−41 |

**Prueba independiente de la suficiencia en estas clases.** De cualquier origen positivo se llega a una unidad x módulo 3. Basta dividir hasta el primer impar y dar su paso. Elegimos j≥0 tal que

    2ʲx ≡ 3ᵖR−h  mod 3^(p+2).

El lado derecho es unidad porque 3∤h. El 2 recorre todas las unidades de cada potencia de tres. En efecto, 4−1 tiene valoración ternaria 1 y al elevar al cubo un número congruente con 1 módulo 3, la valoración de la diferencia con 1 aumenta exactamente en uno. Por tanto 4 tiene orden 3^(b−1) módulo 3ᵇ, y 2 tiene orden doble porque su orden es par. Se puede elegir 0≤j<2·3^(p+1).

Ahora Q=(2ʲx+h)/3ᵖ es entero positivo congruente con R módulo 9. El n construido llega a 2ʲx y de allí a x tras j mitades. Sumar períodos al exponente produce infinitos representantes distintos. Esto vale también para una hipotética identidad ajena al 1, sin presuponer que exista. [Cotejo de 120 levantamientos](evidencia_puente.txt) por cifras ternarias.

**Ejemplo de base de familias.** Para g=17 y ρ=1 resulta Q≡0 mod 9. Todos los positivos comparten futuro con algún

    B(t)=589824t−17,   t≥1,     T¹⁶(B(t))=3¹³t−41.

Así, demostrar la llegada a 1 de todos esos B(t) sería suficiente. El exponente j puede multiplicar el tamaño de la semilla por un factor enorme. La construcción por sí sola no da un umbral X.

## El enlace con la familia 20 módulo 27

Sea P(t)=27t+20, t≥0. Esta familia está fuera de las quince porque es 2 módulo 3. Las trayectorias de las quince sí pasan por ella.

- Para −5, T¹⁶(n)≡−7≡20 módulo 27.
- Para −17, T¹⁶(n)≡−41≡13. Desde 13, las dos paridades llevan a 20 módulo 27. Se obtiene P tras 17 pasos.
- Para −1, sea a=v₂(n+1)≥16. Tras a pasos hay un par 3ᵃq−1≡26, con q impar. Una mitad lleva a 13 y el paso siguiente a 20 módulo 27.

Son citas garantizadas. No se afirma que sean las primeras. [Copa.lean](Copa.lean) comprueba las tres.

## Dos distancias para dibujar la copa

La familia P también representa por sí sola todas las identidades. Cualquier unidad x puede duplicarse entre 0 y 17 veces hasta que 2ʲx≡20 mod 27. Esas duplicaciones se recorren hacia atrás al construir el representante. Para esta conclusión basta la tabla módulo 27. La [visita de una trayectoria excepcional a P hacia delante](METODOS_PARA_X.md#una-comprobación-del-paso-obligado) es una propiedad adicional.

El [criterio de siete saltos en P](FAMILIA_VEINTE.md) añade otra equivalencia sobre la misma familia.

Proponemos enlazar el índice t>0 con su padre ⌊t/2⌋. Este es un árbol de **índices propuesto**. Dibujar una arista no garantiza que las órbitas se encuentren. La raíz P(0)=20 llega a 1 en seis pasos de T. Los dos tipos de arista se reducen así.

| Índice del hijo | Comparación equivalente | Distancia |
|---|---|---:|
| 2u, u≥1 | T(P(2u))=27u+10 frente a P(u)=27u+20 | 10 |
| 2u+1, u≥0 | P(2u+1)=54u+47 frente a 2P(u)=54u+40 | 7 |

**Equivalencia.** Si los dos tipos de pareja se reúnen para todos los u indicados, la inducción sobre t lleva cada P(t) al 1. Por representación, todos los positivos llegan a 1. Recíprocamente, si todos llegan a 1, los dos tipos de pareja se reúnen allí como tarde. [Copa.criterio](Copa.lean) formaliza ambas direcciones. No se exige que los dos relojes ni los dos contadores coincidan.

Esta elección encaja con la [base X](../../FASE_2_RATON_CON_COLLATZ.md#cuándo-la-igualdad-identitaria-equivale-a-collatz). La familia P representa todas las identidades y la reducción propuesta termina en el índice 0. El paso pendiente es certificar las aristas. Para un mínimo excepcional de P bastaría **cualquier** enlace a un índice menor.

## Qué se obtuvo al probar la idea

La [prueba por fases](PRUEBA_POR_FASES.md) permite comparar todas las salidas de los tres fantasmas desde 16 preguntas de imitación. Para las quince clases originales se mantienen los visitantes de la sesión anterior y se amplía el plazo tras la salida. Para los miembros de P que imitan a un fantasma se construye otro miembro de P menor que 9n/16. En ambos casos se da una condición comprobable para que sean gemelos.

Un caso que resuelve la segunda comparación con relojes distintos es

    196607 = P(7281),    98300 = P(3640),
    T¹³¹(196607) = T⁹²(98300) = 44.

El test que iguala los contadores tras la salida fracasa para esta pareja a cualquier plazo. Por eso la siguiente búsqueda debería guardar las reuniones con relojes distintos y localizar qué obliga a cambiar de representante. La igualdad de contadores puede conservarse como filtro rápido. El caso concreto y la distinción entre los dos relojes están [desarrollados en la prueba](PRUEBA_POR_FASES.md#un-fallo-que-no-se-arregla-esperando).

## Reproducción y límites

Desde la raíz, sin escribir oleans en el laboratorio.

```sh
cd depuracion/raton20261212
dir=$(mktemp -d)
lean --version
lean -o "$dir/Salidas.olean" Salidas.lean
LEAN_PATH="$dir" lean -o "$dir/PuenteFases.olean" PuenteFases.lean
LEAN_PATH="$dir" lean Copa.lean
python3 -B cotejar_puente.py --plazo 20 --contraste 12 --longitudes 132
```

Lean 4.32.2 comprueba el criterio de dos distancias, los accesos a P, el traslado con signo, las fórmulas de los candidatos, sus desigualdades, la conservación del resto en la segunda construcción y el empalme condicional. Las consultas de axiomas sólo muestran propext, Classical.choice y Quot.sound. El levantamiento a las quince progresiones, la aplicación de las cotas de Cigarras, los recuentos de fases y las inferencias de densidad se justifican aparte. Las pruebas anteriores del laboratorio se citan con su alcance original. No se atribuye prioridad externa a estas reformulaciones.
