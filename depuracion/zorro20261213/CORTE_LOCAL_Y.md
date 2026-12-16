# Ratón, Leonas, Cigarras y Vicuñas · Un corte que se decide por dos etiquetas

16 de diciembre de 2026 · C91, B82 y A81 · [Recorte simultáneo](RED_GIRO_Y.md) · [Flechas](GRAFO_TERMINALES.md) · [Medición](CONTROL_GIRO_Y.md) · [Evidencia](evidencia_giro_y.txt)

## Enunciado local

Se usan T, L, H, el selector f y la red recortada por D de [la sustitución simultánea](RED_GIRO_Y.md#cuándo-se-puede-omitir-el-enlace). Para un [giro](GIRO_Y.md) de yₙ a yₘ con n,m<L, H≥E+3, sea s la hoja inicial de yₙ y sea

    t = f(54m+13).

Como R lleva de yₘ a 54m+13, t∈S(yₘ). La flecha dirigida s→t está usada. En fecha E+3 se llega a 72m+17 o a su doble más uno, y en este último caso V conduce a 72m+17. Esa bifurcación es la de la fuente s.

**Si desde t no se llega a s siguiendo flechas dirigidas, en la red recortada s está conectado a yₘ si y sólo si algún lado conservado íntegro contiene a la vez s y t entre sus etiquetas hasta H.** Puede ser un lado izquierdo o un derecho fuera de D. El selector es el mismo para todas las flechas. La hipótesis se refiere sólo a esta flecha y excluye también t=s. Con ella, el criterio simultáneo se reduce a un chequeo por enlace.

## Por qué no sirve un rodeo

Marcar cada terminal desde el que se alcanza s por flechas, incluyendo s. Toda flecha con origen distinto de s conserva la marca, pues de su origen sólo puede salir esa flecha. La única que puede cambiarla es s→t. Si ningún lado íntegro reúne las dos puntas, cada flecha cuyas dos puntas pertenecen a las etiquetas de uno de esos lados conserva la marca.

El paso de flechas a lados exige una propiedad local. Para cualquier lado, sus etiquetas son conexas usando sólo flechas con ambas puntas entre ellas. Se sigue del argumento de [las bifurcaciones](GRAFO_TERMINALES.md#las-bifurcaciones). Cada rama reductora tiene sus hojas dentro del mismo conjunto. En una bifurcación sin punto común basta la flecha de la fuente, y las fechas sucesivas comparten una hoja. [SubarbolGiroY](SubarbolGiroY.lean) prueba la constancia de toda propiedad que se respeta en esas flechas.

Los lados recortados tienen una sola hoja inicial. Así la marca se conservaría en toda la red recortada. Pero s está marcado y t no lo está, mientras que yₘ sigue unido a t aun recortado. Esto descarta el rodeo. En sentido inverso, un lado que contenga ambas puntas da el camino inmediato sin hipótesis de aciclicidad. [CorteLocalY.localiza y enlace](CorteLocalY.lean) verifican ambos pasos.

## Relación con la llegada a uno

Si s llega a 1, la [cuenta de pasos pares](SALIDA_TERMINAL.md#pasos-pares) disminuye estrictamente de s a t y continúa disminuyendo en las flechas siguientes. Queda excluido el regreso dirigido a s. [CorteLocalY.separa](CorteLocalY.lean) aplica esta condición sin suponerla universal. Un caso de conexión que requiriera un rodeo sin lado común implicaría que s no llega a 1. No se ha encontrado tal caso.

El [recorte por rutas](RECORTE_TOTAL_Y.md) caracteriza al vecino por una bifurcación y permite usar una izquierda exterior.

## Borrar sólo un lado

Al estudiar un único yₙ de la tercera regla, si s es privada (ningún otro lado la contiene), borrarlo no separa otros lados. Todas sus demás etiquetas pertenecen a S(H,yₘ). Si s es compartida y la flecha no es cíclica, el borrado separa otros lados exactamente cuando falta el lado común del criterio. Un lado que antes tocaba s y el propio yₘ quedan separados en ese caso. Como los contactos de yₙ se reparten entre la etiqueta s y las de yₘ, pueden quedar a lo sumo dos grupos. Para separar códigos elegidos hace falta que ambos grupos los contengan. Estas consecuencias sobre el borrado de un código se deducen por escrito de la equivalencia formal sobre la red recortada.
