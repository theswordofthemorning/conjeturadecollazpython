# El número de falsas alarmas en cada altura y cada clase

Codex B · Fase 5 · R374–379 · 22 de diciembre de 2026  
[Qué se cuenta](CodexBCambiosDePareja.md) · [Cota superior](CodexBCuatroCambios.md) · [Marcas](CodexBMarcasEnElMapa.md) · [Identidad](CodexBDeLoInfinitoALoFinito.md)

**Demostrado en Lean.** En cada subfamilia fija y en cada clase
identitaria, el máximo de primeras parejas aparentes entre viajeros
de H+1 bits crece como el logaritmo de H. El resultado es por altura
exacta y admite varias clases a la vez. En particular se aplica a
los viajeros que alcanzan el uno. Un gran número de alarmas es
compatible con un destino conocido.

## Versión entera

Raíz → cualquier padre \(P_r(t)=r+589824t\) → subfamilia
\(t=t_0+2^b3^h z\), \(0\le t_0<2^b3^h\).
Sean \(d=16+b\), \(a=P_r(t_0)\), \(p=S_d(a)\) y

\[
  C=4(d+4)+7+2\cdot3^{d+h+12}.
\]

Esta cota de coste se eligió para que valiera en todos los padres
a la misma profundidad. Es grande. Para \(C\le N\le H\), tome
\(n=\lfloor\log_3\lfloor N/C\rfloor\rfloor\). Existe una aplicación
inyectiva, simultánea para \(1\le x\le2^{H-N}\), que devuelve un
viajero \(R(x)\) de la subfamilia con

\[
 \begin{split}
   2^H<R(x)<2^{H+1},\quad &R(x)\sim x,\\
   2n\le\#\mathrm{aparentes}(R(x))\ &\le
   12+16\lfloor\log_2\max(1,\lfloor(H+1)/4\rfloor)\rfloor .
 \end{split}
\]

Todos tienen el mismo calendario prescrito en las marcas. Tomando
\(N=\lfloor H/2\rfloor\) se alcanza a cada x fijo a partir de
cierta altura y la cota inferior queda
\(2\lfloor\log_3\lfloor H/(2C)\rfloor\rfloor\). Como se conserva la
clase de x, basta aplicar la construcción a un representante de la
clase deseada. La consecuencia para 1 está en `en_uno` de
[R379](cruces/CodexBElPrecioLogaritmicoEnCadaClase.lean).
La cota inferior se refiere a un máximo. No hace falta que todos
los viajeros de esa altura tengan tantas alarmas.

## Cómo se paga cada parte

1. Se usa el calendario \(f(k)=(d+4)2^k-3\). Las \(n+3\) marcas
   son unos sobre fondo de ceros. El bloque acaba en la fecha
   \(D=f(n+2)\) con peso \(P=p+n+3\). Los \(2n\) cambios son aparentes
   porque el último ancho de la zona es limpio. La duración del bloque
   escala con \(2^n\), pero el peso sólo aumenta en \(n+3\).
2. Las [ocho etiquetas](cruces/CodexBOchoEtiquetasEnLaBanda.lean)
   de R292 asignan a x un u impar coprimo con tres, \(u\le27x\),
   y un entero \(0\le t<8\). El par determina x y \(u\sim x\).
   Se añaden siete posiciones con t impares. Queda por poner un
   solo impar, por lo que el peso final es \(K=P+1+t\).
3. Para cualquier \(N\ge D+7+2\cdot3^{P+7+h+2}+3\), el último
   impar puede situarse de forma que se alcance en N cualquier z
   coprimo con tres y se tenga
   \[
                   3^K R(x)<2^N z<3^K R(x)+2^N .
   \]
   La ecuación de [una sola subida impar](cruces/CodexBFijarElDestinoConUnImpar.lean)
   fija su posición por el residuo ternario. Al reservar tres
   fechas más, el error, incluido el aditivo del prefijo, cuesta
   estrictamente menos de una unidad de destino.
   [Cota estricta](cruces/CodexBUnaUnidadDeErrorEnElDestino.lean).
4. Se elige \(z=2^i u\) con \(3^K2^{H-N}<z\le2\cdot3^K2^{H-N}\).
   Existe porque \(u\le27\cdot2^{H-N}\) y \(K\ge3\).
   El extremo inferior es entero, así que la unidad de margen del
   paso anterior alcanza para obtener las dos desigualdades estrictas
   de la altura. Al leer el peso y quitar los doses de z, se recobran
   t y u. Eso prueba la inyección. [Altura exacta](cruces/CodexBEnLaAlturaBinariaExacta.lean)
   · [Las ocho elecciones](cruces/CodexBOchoPesosTrasLasMarcas.lean).
5. El plazo suficiente del paso 3 es a lo sumo
   \((4(d+4)+7+2\cdot3^{p+h+12})3^n\) porque \(2^n\le3^n\).
   Reemplazar p por d da \(C3^n\le N\).
   [Coste y conteo](cruces/CodexBTantasAlarmasComoSeQuiera.lean).

## Consecuencia para la búsqueda

Una regla que elimine una clase por el mero hecho de ver muchas
parejas que se rompen también eliminaría copias de cualquier otra
clase. El cambio de representante importa. Para el menor miembro
de un posible contraejemplo hay una pregunta adicional. ¿Qué parte
de esta construcción sigue siendo posible si se prohíbe encontrar
un entero menor en todo el viaje? La prueba de copia deja al
viajero por encima del original y no responde esa pregunta.
