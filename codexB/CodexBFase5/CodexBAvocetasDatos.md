# Avocetas · Cuándo resiste cada copia

Codex B · R1235–1249 · [Perfiles de copias](CodexBAvocetasPerfilesDeCopias.md)
· [Lista original](CodexBAvocetasNuevas.md).

Usamos \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares.
Para \(D=2^d,\ 0\le i<D\) sean \(w\) los impares antes de la fecha
\(d\), \(y=T^di,\ s=d-w\). Se supone \(w>0\). Una firma \((w,y)\)
es pregunta de la lista original en \(d\) si aparece por primera vez
y para **cada** copia \(j\) de la firma en esa altura se tiene
\(T^k(3D+j)\ge D\) para \(0\le k\le d\).

**Resultado.** Para cada \(s\) fijo basta memoria finita para decidir
si la firma entra en esa lista, dadas dos palabras correctas. Se leen
los \(d\) bits de \(i\) desde el más significativo, con ceros iniciales,
y las \(d\) paridades de la columna en orden inverso. Las dos lecturas
se pueden hacer por separado. [R1249](cruces/CodexBAvocetasLeerLaColumnaYLasParidades.lean) verifica tanto la equivalencia
como la finitud del espacio de estados.

## Una prueba corta para la rama alta

Desde la fecha \(3s\), la cota que se pide es automática. Hasta
\(k\) hay a lo sumo \(s\) pares, de modo que si \(k\ge3s\),
\(3^{w_k}\ge3^{k-s}\ge2^k\). El segundo paso se deduce de
\(3^2\ge2^3\) y de \(3\ge2\). El término independiente es no
negativo. [R1235](cruces/CodexBAvocetasLasTresVecesDelNumeroDePares.lean) prueba que basta mirar hasta \(\min(d,3s)\).
[R1236](cruces/CodexBAvocetasBastaMirarLasCopiasCercanas.lean) usa el perfil de un representante corto para recuperar
**qué desplazamientos** se han de comprobar en el piso original.
Cambiar directamente la altura de la comprobación puede alterar
el resultado.

## Los datos que se actualizan al leer un bit

La memoria del índice consiste en \(\min(d,3s)\), el resto de \(i\)
módulo \(2^{3s}\) y una tabla booleana. Para \(0\le k,u\le3s\) y un
entero con signo \(c\) de valor absoluto a lo sumo
\(M=(2^s+1)3^{3s}\), se recuerda la comparación
\[
            2^k 2^d\le 3^u(i+3\cdot2^d)+c.
\]
Al anexar el bit \(b\) a \(i\), la nueva entrada se lee en la tabla
anterior con índice \(\lfloor(3^u b+c)/2\rfloor\). Sigue en el
intervalo permitido, incluso con \(c\) negativo. Se comprueba en
[R1239](cruces/CodexBAvocetasLeerElUmbralBitABit.lean) y [R1240](cruces/CodexBAvocetasLosDatosFinitosDelIndice.lean). No es preciso materializar esa tabla para usar el
teorema de finitud.

Para la copia \(j=i+\delta\), se conocen \(|\delta|<2^s\) y los
bits bajos de \(j\). [R1237](cruces/CodexBAvocetasElErrorDeLosPrimerosBits.lean) y [R1238](cruces/CodexBAvocetasUnConjuntoFinitoDeUmbrales.lean) dan el peso \(u=w_k(j)\) y el
término \(E_k(j)=2^kT^kj-3^u j\) a partir de esos bits. La consulta
usa \(c=3^u\delta+E_k(j)\), en el margen permitido porque
\(E_k(j)+2^k\le3^k\). Así se recupera exactamente la desigualdad a
fecha \(k\) de la rama alta. [R1241](cruces/CodexBAvocetasElMismoJuicioSobreCadaCopia.lean), [R1242](cruces/CodexBAvocetasElPerfilYLaTablaDecidenLaLista.lean), [R1243](cruces/CodexBAvocetasElConjuntoFinitoDeDesplazamientos.lean) y [R1244](cruces/CodexBAvocetasLaMarcaFinitaDeCadaPregunta.lean) justifican
la comparación entre columnas con los mismos datos y el mismo perfil.

## Segunda lectura y comprobación

Se empieza con el contador \(p=s\) y el conjunto inicial del perfil.
Un cero reduce el contador y un uno aplica la transición del perfil
con letra \(p\). Al final se exige que cada copia tenga cero pasos
pares iniciales y supere las comparaciones anteriores. La traducción
a conjuntos finitos y operaciones ejecutables está en [R1245](cruces/CodexBAvocetasLaComparacionEnLaTabla.lean), [R1246](cruces/CodexBAvocetasLaLecturaFinalDeLaLista.lean),
[R1247](cruces/CodexBAvocetasLaActualizacionDeLosEstados.lean) y [R1248](cruces/CodexBAvocetasLasParidadesDesdeLaUltimaFecha.lean).

En Lean, `revisa 3 d i (signos d i)` devolvió, por orden,

| \(d\) | 5 | 6 | 7 | 8 | 21 | 22 |
|---|---:|---:|---:|---:|---:|---:|
| \(i\) | 17 | 17 | 81 | 81 | 1398097 | 1398097 |
| Pregunta | sí | no | sí | no | sí | no |

**Límite.** La lectura presupone las paridades verdaderas. No se ha
probado que un lector finito pueda generarlas desde los bits de
\(i\). El número \(s\) sigue libre. El veredicto clasifica las
preguntas que hay que estudiar y deja abierta la reunión de las
dos salidas. El [criterio de los lectores](CodexBAvocetasEstados.md)
pedía reconocer otra propiedad con una sola palabra.
