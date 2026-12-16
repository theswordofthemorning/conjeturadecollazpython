# Ratón, Leonas, Cigarras y Vicuñas · Sustitución simultánea de lados derechos

16 de diciembre de 2026 · C89, B80 y A79 · [Plazos](RELEVO_Y.md) · [Intermedios](PLAZO_PAR_Y.md) · [Corte local](CORTE_LOCAL_Y.md) · [Evidencia](evidencia_giro_y.txt)

## Red comprimida

Para L,H naturales, la [red de huellas](RED_HUELLAS.md) conecta cada lado xₖ=9k+2 o yₖ=81k+20 con todos los terminales de S(H,X) para 0≤k<L. Las fechas son pasos de T, que divide al par por dos y aplica (3a+1)/2 al impar incluso tras 1. Denotamos por S(X) las hojas de fecha cero. Elegir cualquier función f tal que f(X)∈S(X) para X>0.

Conservar todas las incidencias de los x. Para cada [giro](GIRO_Y.md) desde un yₙ admitido a yₘ, de tipo E,c, sea s su única hoja inicial y l su índice distinguido. Aplicar la primera regla que corresponda.

| Condición | Incidencias que se conservan o añaden |
|---|---|
| l<L | Sólo yₙ con s |
| H<E+3 | Sólo yₙ con s |
| m<L | yₙ con s y un enlace de s a f(yₘ) |
| Ninguna o no hay giro | Todas las originales |

**La conectividad es exactamente la de la red inicial para cualquier L,H.** En particular se conservan los mínimos elegidos en cada componente. Los valores de los orígenes permanecen como vértices para que puedan seguir usándose como extremos. Una presentación derecha reducida a su hoja única deja de ser necesaria como paso intermedio. Si el mismo valor tiene presentación izquierda se mantienen las incidencias de ésta.

En un sentido, cada enlace añadido se realiza en la red original porque yₙ e yₘ comparten una hoja desde E+3. En el otro, considerar una etiqueta de yₙ atestiguada en la fecha i≤H. Si l<L, usar s y la [inclusión en xₗ](RELEVO_Y.md#inclusión-para-todo-plazo). Si i<E+3 basta s. Si se añadió el enlace se alcanza yₘ. Hasta la fecha de regreso t basta s o una hoja inicial del destino. Para i>t, la [fórmula del regreso](GIRO_Y.md#etiquetas-después-de-regresar) da s o una etiqueta de yₘ de fecha ≤i−t. Se aplica inducción fuerte en la fecha. Así funcionan todas las sustituciones a la vez, incluso ante ciclos de índices. [RedGiroY.equivalencia](RedGiroY.lean) cubre ambos sentidos.

## Cuándo se puede omitir el enlace

Sea D un conjunto de índices derechos sujetos a alguna de las tres primeras reglas. En la red recortada se dejan en cada yₙ de D sólo sus incidencias de fecha cero, sin añadir enlaces, y se mantiene íntegro el resto. Para **conservar todas las conexiones, incluidos los terminales**, es necesario y suficiente que en la red recortada se pueda ir de s a yₘ para cada n de D al que corresponde la tercera regla.

La necesidad se sigue del contacto. Para la suficiencia, levantar las incidencias de la red comprimida. Cada enlace de la tercera regla se reconstruye por la condición dada si n∈D, y por el contacto original si n∉D. Las incidencias completas se mantienen donde hacen falta. Véase [RecorteGiroY.criterio](RecorteGiroY.lean). Si sólo se desea conservar conexiones entre elegidos, puede sobrar incluso un terminal que quede aislado de todos ellos.

## Una visita que permite el recorte

Basta que para cada n a recortar con m<L haya otro lado admitido X que se mantenga completo y una fecha j con

    Tʲ(X)=yₙ,      j+E+3≤H.

Ese lado contiene s en fecha j y una hoja de yₘ a más tardar en j+E+3. Se recupera así el enlace, incluso si el propio destino m también está recortado. [VisitaGiroY.visita y recortar](VisitaGiroY.lean) lo certifican. Para los giros con l<L o plazo anterior al contacto ni siquiera se requiere esta visita. [El criterio local](CORTE_LOCAL_Y.md) estudia cuándo basta comprobar dos etiquetas.
