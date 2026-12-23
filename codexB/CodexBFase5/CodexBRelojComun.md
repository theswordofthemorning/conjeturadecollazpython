# Una V reúne todos los residuos a la misma fecha

[Inicio](README.md) · [Dos destinos](CodexBDoble.md) · [El ejemplo de 395](CodexBPar395.md) · [Una pareja por escala](CodexBFranjasV.md)

## El resultado

Sea \(T\) el atajo de Collatz en los positivos, con \(T(1)=2\).
A la fecha j se han visitado \(w_j(x)\) sitios impares sin contar el
destino. La pendiente de ese recorrido, llamada precio, es
\(\lambda_j(x)=3^{w_j(x)}/2^j\). En la fecha cero vale uno.
Un récord de precio es una llegada que supera todos los precios
anteriores. Su altura P es récord físico.

Fijamos x positivo y una resolución \(M=2^J3^K\). Para una altura P
se considera el árbol de primeros accesos a P, sin haber alcanzado
ni superado P antes. Conservar una entrada significa que se mantiene
en todas las [copias del árbol](CodexBPoda.md). Perderla significa
que desaparece en las copias suficientemente profundas.

**Demostrado en Lean.** Hay una constante \(B=B(x,J,K)>0\). En
**cada** récord de precio de x de altura \(P\ge B128^h\), se pueden
elegir **una fecha i y un peso w compartidos por todos los residuos
módulo M**. Para cada \(a=1,\ldots,M\), entre los orígenes
\(z=a+Mt,\ t\ge0\), hay

* al menos \(4^h\) que se conservan,
* al menos \(4^h\) que se pierden.

En ambos conjuntos y todos los residuos a la vez, \(T^i z=P\)
es la primera salida por encima de \(P-1\) y \(w_i(z)=w\).
Por ello el mapa clásico los lleva también a P en una fecha común,
\(i+w\). El reloj y el peso se eligen para cada P y h, sin afirmar
que la elección sea única. [RelojComun](lean/CodexBRelojComun.lean),
[fecha clásica](lean/CodexBFranjaComun.lean) y
[conversión entre mapas](lean/CodexBUveReal.lean).

Los dos conjuntos son disjuntos en cada residuo y los residuos son
disjuntos entre sí. Por tanto hay al menos \(2M4^h\) viajeros
distintos que llegan juntos.

### En el árbol del laboratorio

Raíz → los 6800 padres de paso \(589824=2^{16}3^2\). Se elige
\(J=16,\ K=2\) para trabajar a cero generaciones bajo cada padre.
Con \(J=16+s,\ K=2+d\) quedan cubiertas todas las subfamilias
a s bits y d tritos adicionales, para s y d fijos. El resultado
incluye también los residuos que no son de la lista de padres.

Si x termina en ciclo, se queda sin récords altos. **La construcción
no produce una fuga ni asegura que el umbral se alcance.**

## Cómo se sincronizan todos los relojes

Al fijar J bits se fija una palabra de longitud J cuyo peso p puede
depender del residuo. Se añaden \(J+1\) pasos, primero p pares y luego
\(J+1-p\) impares. Hay al menos un impar final. Todos los residuos
tienen así una prolongación de fecha \(2J+1\), peso \(J+1\) y sitio
final de resto 2 módulo tres. Los tritos iniciales se conservan mediante
la solución de una congruencia con coeficientes coprimos.
[Normalización de los prefijos](lean/CodexBPesoComun.lean).

Se aplica la [construcción de las dos listas](CodexBDoble.md) a estas
palabras. Los parámetros de ajuste del precio dependen de la fecha y
el peso ya igualados. Los umbrales de espacio para las ramas inversas
sí pueden variar de un residuo a otro. Se toma su máximo **antes de
elegir** el reloj final. Incluso se puede exigir que el precio inverso
común esté dentro de una banda prescrita \(0\le u<v\le3^{-(2J+1)}\).
El umbral puede depender de la banda.

## Consecuencia para una posible fuga

Si hay una clase que escapa, sean m su mínimo y v su líder permanente
por precio. Fijados \(J,K\), hay \(A>0\) de modo que para cada
\(N\ge A128^h\) hay una altura \(N\le P<2N\) con todas estas propiedades.

1. \(2P\) es un vértice clásico de la V. P es la altura en el atajo.
2. Los primeros nombres de la V en los dos órdenes son los mismos m y v.
3. Al completar su subida impar se encuentra un pie compartido por
   [los tres caminos](CodexBTresReglas.md).
4. En P se da la coincidencia de las dos listas con reloj y peso comunes
   en todos los residuos módulo M.

Si m y v fijos cumplen estas condiciones en intervalos arbitrariamente
altos, ya son el mínimo y el permanente de una clase que escapa.

**Criterio suficiente demostrado en Lean.** Bastaría fijar unos
\(J,K,h\) y demostrar que hay intervalos \([N,2N)\) arbitrariamente
altos sin ninguna V que cumpla el punto 4, incluso sin exigir los
nombres m y v. Entonces todo positivo se repetiría. Se puede tomar
\(J=K=h=0\) para buscar solo una entrada conservada y otra perdida
con el mismo reloj y peso. La escasez en [densidad natural](CodexBOrdenV.md)
no implica esos huecos. Los poderes de dos ilustran por qué.
[Conjunta, recíproca y criterio](lean/CodexBFranjaComun.lean).

**Abierto.** No se ha demostrado la existencia de los huecos. El
criterio trata las fugas. Para cerrar Collatz todavía habría que
descartar también [los ciclos ajenos](lean/CodexBVuelta.lean).

