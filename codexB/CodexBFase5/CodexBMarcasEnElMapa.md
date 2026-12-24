# Dos franjas limpias iguales entre tres marcas

Codex B · Fase 5 · R365–373 · 22 de diciembre de 2026  
[Primera pareja](CodexBCambiosDePareja.md) · [La red de 45](CodexBCuartoPiso.md) · [Coste por altura](CodexBPrecioLogaritmico.md)

**Demostrado en Lean.** Se puede leer un tramo completo del mapa de
cambios a partir de las fechas de tres marcas. También se puede
invertir la lectura y recuperar las posiciones de las tres marcas.
Al invertir todos sus bits, el tramo del mapa tiene los mismos
índices de encuentro y ruptura, aunque el número de impares cambie.

## La fórmula

Elija dos bits distintos u y v. En la tira de paridades de T hay
marcas u en las posiciones \(a-1,b-1,c-1\), con

\[
        a\ge1,\qquad b\ge 2a+3,\qquad c\ge2b+3.
\]

Todas las demás letras de \(a-1\) a \(2c-1\) son v. Antes de \(a-1\)
se permite cualquier comienzo. En los anchos de \(b+1\) a c,
ambos incluidos, la lectura completa da esta tabla.

| Primer ancho | Último ancho | Primera pareja | Número de anchos |
|---:|---:|---|---:|
| \(b+1\) | \(c-b-2\) | \((b,b+1)\) | \(c-2b-2\) |
| \(c-b-1\) | \(c-b+a-1\) | Limpio | \(a+1\) |
| \(c-b+a\) | \(c-a-1\) | \((a,c-b+a)\) | \(b-2a\) |
| \(c-a\) | \(c\) | Limpio | \(a+1\) |

Por ejemplo, si \(a=1,b=5,c=13\), los anchos 6 a 13 dan la pareja
\((5,6)\) en 6, dos anchos limpios, la pareja \((1,9)\) en 9 a 11
y dos anchos limpios más. La segunda banda ocupada tiene tres
anchos. En ambos casos la diferencia entre los dos enteros es
distinta de cero. Una marca rompe la coincidencia.

**Por qué es exhaustiva.** Si la primera ventana empieza en \(i<b\),
su marca de \(b-1\) sólo se puede alinear con la de \(c-1\).
Esto exige \(j=c-b+i\) y \(i\ge a\), pues antes de a se vería otra
marca. En cambio, si empieza en \(i\ge b\), el segundo dibujo
necesita terminar antes de la siguiente marca. Al elegir el menor
j disponible en cada caso y comprobar la primera letra distinta
se obtienen los dos relojes de la tabla.
[Localización](cruces/CodexBTresMarcasEnLaPalabra.lean) ·
[Fechas exactas](cruces/CodexBLosDosRelojesDeLasMarcas.lean) ·
[Exhaustividad](cruces/CodexBDosHuecosConLaMismaLongitud.lean).

Los primeros índices de las dos parejas dan b y a respectivamente.
De sus últimos anchos \(m_1,m_2\) se recupera c de dos maneras,

\[
                c=m_1+b+2=m_2+a+1 .
\]

El primer hueco limpio mide lo mismo que el segundo aunque las
dos zonas ocupadas tengan tamaños distintos. Al pasar a las tres
marcas siguientes, desplazando sólo una, se enlazan tramos sin
solapamiento. [Recuento e inversa](cruces/CodexBElMapaDeLosHuecos.lean).

## Un calendario en cada padre

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=t_0+2^b3^h z,\ 0\le t_0<2^b3^h\).
Desde aquí b designa la profundidad binaria. Sea
\(d=16+b\), \(x=P_r(t_0)\). Fije un calendario de enteros

\[
 f(0)=d+1,\qquad f(k+1)\ge2f(k)+3 .
\]

Para n tramos se ponen \(n+3\) marcas, desde \(f(0)-1\) hasta
\(f(n+2)-1\), con el bit de fondo en las restantes posiciones
a partir de d. Escriba \(D=f(n+2)\). Una sola clase de z módulo
\(2^{D-d}\) realiza todo lo pedido. La subfamilia resultante queda
a \(D-16\) bits y h tritos bajo el padre. En los anchos
\(f(1)+1\) a \(f(n+1)\) hay **exactamente \(2n\) cambios**.
[Escritura de cualquier palabra](cruces/CodexBEscribirTodosLosBits.lean)
· [Calendario y recíproca](cruces/CodexBUnCalendarioAMedida.lean).

## Lo que las fechas no pueden distinguir

Sea \(p=S_d(x)\). En D pasos, las marcas 1 sobre fondo 0 dan peso
\(p+n+3\). Las marcas 0 sobre fondo 1 dan peso \(p+D-d-(n+3)\).
La distancia entre pesos es \(D-d-2(n+3)\). El mapa de primeras
parejas es el mismo ancho por ancho en todo el tramo de la tabla.
El signo de la diferencia en la pareja de posiciones consecutivas
distingue los dos fondos para viajeros positivos, porque un paso
par disminuye y uno impar aumenta.
[Pesos](cruces/CodexBElPesoDeUnaSerie.lean).

Se puede imponer también el mismo peso final y la misma fecha de
copia en la red de 45. Si \(D\le H\) y \(L\ge2\cdot3^{H+h+2}\),
cada dirección de las marcas admite una copia de **todos los
viajeros** w. En \(2H+L\) pasos se alcanza \(T w\) con peso \(H+1\).
Al comparar la copia de w en una dirección con la de z en la otra,
el conjunto de vectores realizables por cadenas de 45 coincide
exactamente con el de w y z. Vale en ambos sentidos para cada vector.
Al poner \(w=z\) incluso se obtiene un encuentro efectivo a la
misma fecha y con el mismo peso.

[Subfamilia y conservación](cruces/CodexBLaSubfamiliaDeLasMarcas.lean)
· [Las dos copias](cruces/CodexBElMismoMapaConPesosOpuestos.lean).
La identidad del dibujo local por sí sola deja libre la relación
entre los dos destinos. La red conserva las relaciones que ya había
entre los viajeros elegidos. El [precio logarítmico](CodexBPrecioLogaritmico.md)
usa la orientación de peso bajo para reducir el tamaño del origen.
