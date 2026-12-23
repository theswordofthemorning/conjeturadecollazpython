# Una misma pareja en cada franja de V

[Inicio](README.md) · [El primer pendiente](CodexBMinimo.md) ·
[Cómo se comparan los precios](CodexBCentro.md) · [Tres caminos](CodexBComponentes.md)

## Qué se observa en cada V

Considere un entero \(P\equiv2\bmod3\). La V del mapa clásico
está en \(2P\). Su entrada impar es \((2P-1)/3\) y la par es \(4P\).
En el atajo T, el paso impar va directamente a \(P\).

Se compara a los positivos que llegan a P con todos los sitios
anteriores estrictamente menores que P. Se exige por lo menos un paso.
La comparación produce dos nombres.

* **Físico.** Se toma el menor entero entre esos orígenes.
* **Por precio.** Se restringe a llegadas que marcan récord estricto
  de \(\lambda_i=3^{w_i}/2^i\), con \(w_i\) el número de pasos impares.
  En ese conjunto gana la mayor \(\lambda_i\). En igualdad gana
  el entero menor.

Las definiciones están en [Franja](lean/CodexBFranja.lean) y
[UmbralArbol](lean/CodexBUmbralArbol.lean). La segunda comparación
describe lo que ocurre con el orden de los enteros al apartarse
del centro por [copias de alta precisión](CodexBPoda.md).
En una V fija se lee un liderazgo local. Alguien más pequeño
podría pasar por P tras una excursión mayor.

## El resultado central

**Demostrado en Lean.** Fije dos positivos \(m,v\), permitiendo
\(m=v\). En cada franja \(N\le P<2N\) marque si existe al menos
una V en la que los líderes son precisamente \(m,v\), en ese orden.

Las respuestas acaban siendo todas iguales. La respuesta final es sí
exactamente si

1. \(m\) es el mínimo de una clase de trayectorias que se reúnen,
   con relojes libres.
2. \(v\) **nunca** tiene una derrota por precio en ninguna fecha de
   su órbita, aun sin límite de altura para los visitantes.
3. Ambos pertenecen a la misma clase.

Estas tres condiciones equivalen a escoger los dos representantes de
una misma clase que escapa. Cada una de esas clases tiene uno de cada
tipo. Para la existencia y unicidad del segundo véase
[CentroFuga.representante](lean/CodexBCentroFuga.lean).
La dicotomía por pareja es [UvesDisjuntas.estable](lean/CodexBUvesDisjuntas.lean).

Si la respuesta es sí, hay \(A,D,B\) fijos tales que para todo
\(N\ge B\) se puede escoger la V y un tiempo \(t\ge0\) con

| Mapa clásico | Desde m | Desde v | Sitio |
|---|---:|---:|---:|
| Entrada impar | \(A+t\) | \(D+t\) | \((2P-1)/3\) |
| V | \(A+t+1\) | \(D+t+1\) | \(2P\) |
| Después | \(A+t+2\) | \(D+t+2\) | \(P\) |

Entonces m es también el menor positivo que **jamás** llega a P.
Los dos nombres pueden haber confluido mucho antes de la V.
La conclusión no afirma que estuvieran en brazos distintos.
La V cambia necesariamente al pasar de \(N=2^k\) a \(2^{k+1}\).
Véanse [UveReal](lean/CodexBUveReal.lean) y
[UvesDisjuntas.reloj](lean/CodexBUvesDisjuntas.lean).

## Por qué se pasa de arbitrariamente lejos a todas las escalas

* Si el mismo m encabeza salidas arbitrariamente altas, encabeza
  alguna salida en cada techo desde su nacimiento. Por
  [permanencia física](lean/CodexBPermanencia.lean) es el mínimo
  de su clase y no repite.
* Si \(T^i z=T^j v\) y z derrota a v por precio, todas las V donde v
  todavía gana satisfacen
  \[
    P\le 2^j v + 2(3^i v)^2.
  \]
  La [prueba](lean/CodexBPrecioEnCima.lean) usa la
  [cota de sexta potencia](CodexBSexta.md). A suficiente altura la
  visita ya ocurrió. Si la llegada de v marca récord, el precio
  rival se prolonga por el sufijo y también puede competir.
  Un v que gana a alturas sin límite es por tanto permanente.
* En el otro sentido se usa el control de cola `PrecioCamino.alta` de
  fase 4. En una órbita sin repeticiones se puede elegir una fecha a
  tras la cual todos los sitios superan una cota fija. Con \(z=T^a v\)
  queda, para todo i,
  \[
       \lambda_i(z) z\le T^i z\le(8/7)\lambda_i(z)z .
  \]
  El primer cruce de \(\lfloor N/z\rfloor+1\) por la pendiente
  en la cola sitúa un récord físico y de pendiente en
  \(N<P,\ P+1<2N\), una vez superados también los precios del prefijo.
  Véanse [RecordCercano](lean/CodexBRecordCercano.lean) y
  [FranjaRecord.escala](lean/CodexBFranjaRecord.lean).
* Tras la reunión de m y v, todo récord suficientemente alto de
  pendiente de v se ve también desde m, una vez que ambos prefijos
  están por debajo. La conversión de reloj suma un paso por cada
  impar del atajo.

La elección de a depende de la órbita. El resultado por franjas
disjuntas no da aquí un umbral uniforme para todos los pares.

## Cuando interesa el nombre y no sólo la V

Para una cima **par** P hay un único pie \(y\) de resto 1 o 3 módulo 6
cuya primera cima es P. Si m y v encabezan P, y se encuentra en los
tres recorridos
\[
       L^i(m)=J^i(m)=y,\qquad L_*^j(v)=y
\]
para ciertas fechas i y j. El trayecto de L hasta y usa antes sólo cimas
menores que P, así que coincide paso a paso con J. Esto ya se obtiene
**para una sola cima**, sin hipótesis sobre la órbita futura.
La [proyección del líder por precio](lean/CodexBCabezaProyectada.lean)
usa una copia suficientemente grande del árbol podado y devuelve
su última subida a la cima de partida.
Véanse [TramosReales.igual](lean/CodexBTramosReales.lean) y
[ReencuentroV.finito](lean/CodexBReencuentroV.lean).

Para el par de una clase que escapa, cada intervalo \(N\le D<2N\)
suficientemente alto contiene un testigo D cuya racha impar se completa
hasta una cima par con ese pie común. Si \(N=3^k\), el pie satisface
\[
             2^{k+1}\le y+1,\qquad y<2\cdot3^k .
\]
La desigualdad se deduce de \(y+1=2^d u,\ D+1=3^d u\).
Además en cada banda \([2^k,3^k)\) suficientemente alta hay una cima
par con los mismos dos líderes. Las bandas de cimas pares pueden solaparse.
Véanse [ParejaFranja](lean/CodexBParejaFranja.lean) y
[ReencuentroV.simultanea y localiza](lean/CodexBReencuentroV.lean).

## Qué se pierde al mirar únicamente la frontera

Para \(k\ge1\), el primer positivo \(A_k\) que alcanza \(2^k\)
o lo supera es el mínimo físico entre todas las cimas pares
\(2^k\le P<3^k,\ P\equiv2\bmod6\). Basta completar la primera racha
que atraviesa el umbral. \(A_k\) es monótono y se fija en m si y sólo si
m es el menor positivo que escapa. Véanse
[MinimoFranja](lean/CodexBMinimoFranja.lean) y
[EstableFranja](lean/CodexBEstableFranja.lean).

Una clase que termina en ciclo acaba dentro de cada techo alto para
cada origen fijo. De ahí la necesidad de la segunda señal en
[el mínimo combinado](CodexBMinimo.md).

