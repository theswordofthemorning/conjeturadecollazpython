# Ratón, Leonas, Cigarras y Vicuñas · Orden de las prolongaciones

16 de diciembre de 2026 · C109, B100 y A99 · [Lean](OrdenHuellas.lean) · [Sin saltos](RITMO_HUELLAS.md) · [Evidencia](evidencia_prolongaciones.txt)

## Un representante para cada ampliación finita

Sobre los positivos T divide al par por dos y lleva al impar a (3x+1)/2, aun después de 1. En la [red inicial](RED_HUELLAS.md), L limita los índices de ambos lados y H el plazo común. Sea B el conjunto de terminales de una componente inicial. Para cada lado x de ella y cada i≥0 poner

    F(x,i) = B ∪ ⋃ {S(T^r x) : 0≤r≤i},

donde S reúne las hojas por las bajadas P,D,R,V. Aquí se conservan los terminales concretos. Tocar uno de otra componente no incorpora automáticamente los demás de esa componente a F.

**Para cualesquiera dos lados x,y de la componente y dos plazos i,j, uno de F(x,i) y F(y,j) contiene al otro.** Por tanto en cualquier lista finita no vacía de prolongaciones individuales hay una sola de ellas que basta para cubrir la unión. Puede haber varios máximos empatados. Se puede prolongar únicamente un representante por componente sin alterar las conexiones entre los lados iniciales. En efecto, las hojas omitidas ya están conectadas con su lado a través de la componente inicial y el representante que se conserva. El argumento se aplica simultáneamente en todas las componentes.

La elección depende del plazo. En particular el código mínimo puede resultar insuficiente. El [control de prolongaciones](CONTROL_PROLONGACIONES.md) identifica casos en que hace falta otro lado. Sin límite de fechas hay una [afirmación más fuerte](PROLONGACION_TOTAL.md).

## Una frontera común

Para cualquier conjunto C de terminales, permitir un arco dirigido desde sₙ a e(18n+13) si S(18n+13)⊆C. Aquí sₙ es la única hoja de 16n+11 y e un selector fijo. La [biyección de fuentes](GRAFO_TERMINALES.md) asegura un único arco posible por origen. Las hojas de un valor a con S(a)⊆C están conectadas por estos arcos sin orientación. Se prueba por inducción en a. Las bifurcaciones ordinarias se reúnen más abajo. En la bifurcación excepcional 24n+17 cabe toda la rama D y el arco está permitido. Las hojas de fechas consecutivas se tocan. [HojasComunes](HojasComunes.lean) demuestra la versión equivalente por conservación de predicados. Allí se usa un conjunto de naturales que puede incluir los lados de la componente, y la condición de cabida sólo se evalúa en terminales.

Supongamos que hay contactos en ambas direcciones fuera de la otra huella. Tomar C=F(x,i)∩F(y,j). En cada trayectoria ir a la primera fecha que sale de C. En los dos prefijos previos, así como en toda la componente original, caben las hojas en C. Por la [fórmula de salida](SALIDA_TERMINAL.md), en la primera salida se añade exactamente la rama S(18n+13) y sₙ ya estaba en la fecha anterior. De ahí que su arco esté prohibido. Los dos sₙ obtenidos están conectados por arcos permitidos y ninguno tiene sucesor permitido. Tienen que coincidir. En efecto, llegar a un punto sin sucesor es un predicado constante a través de los arcos de un grafo funcional. No se necesita aciclicidad.

Por unicidad de la fuente, las dos salidas introducen la misma rama. Ésta pertenece por completo a ambas huellas y por tanto a C, contradicción. [orden, comparar y maximo](OrdenHuellas.lean) formalizan el argumento. La relación de inclusión sólo se afirma dentro de la misma componente inicial.

## La componente de uno

Si un lado ya está conectado con 1, todas las hojas de todas sus fechas futuras pertenecen a la componente inicial de 1. En caso contrario, en la primera salida habría dos terminales sin sucesor permitido, 1 y sₙ>1, conectados entre sí. [base](OrdenHuellas.lean) prueba la contradicción. Al aumentar los plazos, esta componente puede recibir nuevos lados procedentes del exterior. Sus propios lados iniciales no aportan el primer contacto exterior.
