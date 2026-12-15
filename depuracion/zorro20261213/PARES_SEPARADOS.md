# Ratón y Leonas · Dos impares entre pares

15 de diciembre de 2026 · [Bloques de longitud fija](BLOQUES_SIN_TOPE.md) · [Tandas](TANDAS.md) · [Control independiente](evidencia_pares_separados.txt)

**La separación mínima para excluir uniformemente las tres reglas es dos.** Tomar cualquiera de los [6800 padres](QUINCE_MENOS.md) módulo 589824 y cualquier origen positivo n de ese padre. Se usa T, que divide por dos al par y lleva el impar x a (3x+1)/2. El reloj continúa después de 1. Las letras I y P indican la paridad de la entrada, antes de aplicar T.

Desde el índice 16, empezar con I y dejar al menos dos I entre cada P y la P siguiente. Se puede variar la separación y terminar en cualquier posición. En **cada** corte después de leer al menos una letra de esa palabra faltan la visita afín al centro y las dos visitas a la derecha. Esto impide F, C₁ y C₂. Por ejemplo, la palabra IPIIPIIIIP cumple la condición en todos sus prefijos. La restricción afecta a tres maneras de certificar un encuentro con un menor. La existencia de otros encuentros y la conexión con 1 quedan abiertas.

## El borde y las familias

Con una sola I entre pares la conclusión uniforme ya falla. El origen 55 043 931 del padre 190299 lee IPIPIPIP. En el corte 24 llega a 47 076 958, menor que el origen. La pendiente del visitante con reloj cero es 3¹⁷=129 140 163, menor que el paso 9·2²⁴=150 994 944. Toda la progresión se reduce a menores. [Lean](DosEntrePares.lean) certifica el teorema y el ejemplo.

Para cada padre y cada palabra de longitud L hay exactamente una clase de paso 9·2^(16+L). Al añadir una letra al corte H, los dos hijos difieren en 9·2ᴴ. En la imagen difieren en 3^(w_H+2), impar, donde w_H cuenta las entradas impares en 0,…,H−1. Esto prueba existencia y unicidad por inducción. [PalabraDos](PalabraDos.lean) formaliza la existencia y la exclusión simultánea en todos los prefijos.

Sean a₀=1, a₁=1 y a₂=2. Para L≥3 se tiene a_L=a_(L−1)+a_(L−3). Las palabras que terminan en I se obtienen añadiendo I. Las que terminan en P acaban en IIP, pues se empieza por I y se prohíben PP y PIP. Así quedan como mínimo 6800·a_L clases sin cerrar por estas reglas en el corte 16+L para L≥1. La fracción a_L/2ᴸ tiende a cero, pues cada grupo disjunto de tres letras admite a lo sumo cuatro patrones. En L=12 son 88 de 4096 por padre.

**El orden de los cuantificadores importa.** Si un único n mantuviera la separación indefinidamente, su órbita tendería a infinito. Para x=Tʰ(n) con h≥16 las cuatro posibilidades PII, IPI, IIP, III dan respectivamente 8·T³(x) igual a 9x+10, 9x+7, 9x+5, 27x+19. Mientras dure la condición,

    8ᵏ·(T^(h+3k)(n)+5) ≥ 9ᵏ·(Tʰ(n)+5).

[CreceDos](CreceDos.lean) prueba esta desigualdad y, en el caso infinito, Tʰ(n)≥K para todo h≥16+3K. La construcción de las clases finitas permite variar n con L. Queda abierto si existe un entero positivo con la condición infinita.

## Cómo se conserva el mismo origen

En el corte H escribir X=Tᴴ(n), p=w_H+2. Para un sitio z de exponente e se pide un [visitante](MESETA_UNIVERSAL.md#qué-visita-se-admite) m con 0<m<n, un reloj j, Tʲ(m)=z, v=wⱼ(m)≤e y 2ʲ·3^(e−v)≤9·2ᴴ. Se usa e=p para X y e=p+1 para 3X+a con a=1,2. La fórmula es la misma en todos los miembros de la progresión.

Se recorre la palabra del origen hacia atrás en piezas I o IP. Cada pieza retira un impar. En el visitante se retira también un impar y se admiten todos los pares que le sigan. Los relojes pueden ser distintos. En todo prefijo se tiene 2ᴴ<3^w_H por w₁₆≥11 y la separación. En concreto, si hace falta agregar IP a un prefijo vacío o terminado en I, dicho prefijo ya cumple 4·2ᴴ<3·3^w_H. La desigualdad obliga al visitante a tener peso positivo antes de cada retroceso.

Para un derecho, deshacer el último impar y sus b pares finales. Con B=2ᵇ, k=b+1 y R=2ᵏ, el sitio Y anterior satisface 3Y+1=2B(3X+a). Elegir 3C+1=9R+B(3−a). La nueva posición y el coste, con j y v actualizados, son

    Y+2C+1 = R(X+7),   v≤p,   2^(j+k)·3^(p−v) ≤ 9·2ᴴ.

Para retroceder una pieza del origen escribir t=0 para I y t=1 para IP. Ahora b cuenta los pares finales de la pieza del visitante. Poner k′=k+b−t y S=2^k′. Al sustituir 3X′+1=2^(1+t)X y 3Y′+1=2^(1+b)Y se obtiene

    t=0    3C′+1    = 2ᵇ(2C+1)+3S
    t=1    3C′+1+4S = 2ᵇ(2C+1).

El coste se conserva al cancelar el mismo factor 2^(1+t). [Alturas](AlturaDos.lean) y [relojes](RelojesDos.lean) se comprueban por separado. El permiso r empieza en 1. Sólo se retira IP con r=1. Tras la pieza se pone r=1−t. Esto exige una I suelta entre dos piezas IP.

## La parte finita de la prueba

La región tiene k≥1, C≥1, 3C<10R y, si r=1, C>R. Después de un retroceso se cumple además 4C′<13S. Para k<9 se usa una lista de estados permitidos. Los demás k se tratan por las desigualdades generales. Como k sólo puede bajar una unidad por pieza, basta incluir las entradas desde k=9. Las [máscaras](MascarasDos.lean) contienen 1091 estados. El [núcleo de Lean](TablaDosLotes.lean) verifica las entradas, las transiciones de la [tabla](TablaDos.lean) y las pruebas en el corte 16. La [aplicación de la tabla](UsaTablaDos.lean) incluye la frontera k=9.

En H=16 el coste da j+k≤v+6 y 2^(j+k)·3¹¹≤2¹⁶·3ᵛ. Como v≤j, quedan k≤6 y 81 combinaciones de k y C. Para cada una se examinan los residuos de X hasta módulo 3¹¹. Cada cifra nueva fija a la vez una cifra del origen en X y una del visitante en Y=R(X+7)−2C−1. [El árbol conjunto](AnclasVariables.lean) descarta un residuo si X es incompatible con el peso del origen o si Y carece de inversas con ese presupuesto. Sólo se deja aparte k=1, C=6. Entonces Y=2X+1 y un paso impar adicional llega a 3X+2 con el coste permitido. [En el corte 16](BaseVariable.lean) ese derecho ya está excluido.

Con los dos derechos excluidos en todos los cortes posteriores a 16, el [centro](CentroBloque.lean) se trata por inducción. El primer paso está cubierto por [la racha inicial](AntesBloque.lean). Tras una entrada impar, llegar por un par exigiría el derecho 1 anterior. Tras una entrada par precedida de impar, el nuevo sitio vale 1 módulo 3 y sólo admite predecesor par. Volver por el mismo paso exigiría una visita al centro anterior. El reloj cero queda fuera por la desigualdad de crecimiento.

Se conservan dos derivaciones. Para [tres o más impares](TresEntrePares.lean) se usó la coordenada X+3 con [desigualdades específicas](ZonaVariable.lean) y [anclas](AnclasLotes.lean). [La prueba para dos](SeparacionDos.lean) usa X+7 para que los desplazamientos se mantengan positivos.

## Verificación y siguiente pregunta

Con Lean 4.32.2 se revisaron los axiomas de los resultados. Se usan propext, Classical.choice y Quot.sound. Para contrastar las [tablas](evidencia_estados_dos.txt) y los [cálculos](evidencia_pares_separados.txt) desde esta carpeta se puede ejecutar

    python3 -B generar_estados_dos.py --salida .
    python3 -B control_pares_separados.py --largo 12

El [control](control_pares_separados.py) rehace los 6800 padres a partir del árbol original. Para las 81 combinaciones busca inversas enteras de Y en vez de ramificar por cifras ternarias. Tampoco encuentra visitantes en esos 550 800 cruces. Contrasta la recurrencia hasta L=12 y la construcción de 204 800 orígenes en una muestra de 50 padres.

La primera ruptura de la separación es PP o PIP. Conviene averiguar por qué puerta puede entrar una visita en cada una y qué clases obtienen de hecho un enlace con un menor.

[La primera ruptura](PRIMERA_RUPTURA.md) descarta PIP y decide F en PP mediante el izquierdo anterior. En cinco clases de IPP sólo sirve la terna.
