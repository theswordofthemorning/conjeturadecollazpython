# Leonas y Vicuñas · Dos destinos regidos por un solo signo

[Avisos iniciales](AVISO_PREVIO.md) · [Otras visitas](DERECHA.md) · [Conteo a trece cifras internas](TRES_ESTADOS.md)

Trabajamos en positivos con \(T(z)=z/2\) para el par y
\(T(z)=(3z+1)/2\) para el impar. El reloj sigue tras visitar 1.
\(w_j\) cuenta los sitios impares de 0 a \(j-1\).
Una visita útil para \(x\) es la de un \(0<y<x\) a un sitio de la
órbita de \(x\), con fechas libres. Mantenemos el mismo \(x\) en
todas las operaciones.

## F4-235. El primer destino

En las 1360 cabeceras distintas \(x\bmod2^{16}\) de los
[6800 padres](../zorro20261213/padres_tres_20261215.txt), tomar el
representante menor no negativo \(x\) y poner \(U=T^{16}x,\ W=w_{16}\).
Una ruta desde \(y<x\) hasta \(\lfloor U/3\rfloor\) en \(l\) pasos
con \(p\le W-1\) impares se levanta para toda la cabecera si
\(2^l3^{W-1-p}\le2^{16}\). Se aumenta \(y\) en \(2^l3^{W-1-p}q\)
cuando \(x\) aumenta en \(2^{16}q\).

El [ensayo](control/izquierdaInicial.py) invierte hasta gastar ese
peso y vuelve a ejecutar la ruta encontrada. En el [desglose por peso](evidencia/ramas/izquierdaInicial.csv)
de las 610 cabeceras con testigo, 362 tenían aviso en F4-228 y las
248 adicionales son de peso 11. Para ese peso el propio destino ya
es menor y el signo de F4-57 ya exige el bit 1. Las 248 confirmaciones
no suman al saldo binario.

## F4-236. Elección y encuentro

Para \(Z=T^j x\), \(a=Z\bmod3\ne0\), usar
\[
             L(Z)=(Z-a)/3,\qquad R(Z)=3Z+a.
\]
El signo es la paridad del **primer** sitio de resto 1 módulo 3
a partir de \(Z\), incluyéndolo. Si el resto es 2, las paridades de
\(Z,L(Z),R(Z)\) coinciden y
\[
 T L(Z)=L(TZ),\quad T R(Z)=R(TZ),\quad TZ\bmod3=1+(Z\bmod2).
\]
La primera racha de unos mide \(v_2(Z+1)\), de modo que la espera
termina. Al llegar al resto 1, si el bit es 0 se tiene \(T L(Z)=TZ\)
y si es 1 se tiene \(T R(Z)=TZ\), evaluando allí las expresiones.
Por tanto, si el primer resto 1 se da tras \(i\) pasos, el destino
elegido al inicio se reúne con \(Z\) en exactamente la fecha de
consulta \(i+1\), sin exigir que sea la primera coincidencia.

Encontrar un visitante menor para \(L\) descarta el signo 0 de un
posible mínimo. Uno para \(R\) descarta el signo 1. Si tenemos ambos,
el origen tiene socio, aunque aún no hayamos leído ese bit. Para el
caso impar también valen
\[
 T(3Z+1)=TZ,\qquad L(TZ)=(Z-1)/2,\qquad R(TZ)=T(3Z+2).
\]
Esto reúne los controles de [F4-156](ALTURA.md) y la selección de
[F4-154](DERECHA.md). [UnSigno](lean/UnSigno.lean) prueba la existencia
y unicidad del signo, los encuentros y las identidades de progresiones.

## F4-237. Un único repertorio de continuaciones ternarias

Ahora \(x=r+589824t\), \(t\ge0\), \(U=T^{16}x\).
Para \(D=U,L=L(U),R=R(U)\) escribir respectivamente \(g=0,-1,1\) y
\(v=W+g\). En \(t=t_0+3^b q\) el destino crece en \(3^{v+2+b}q\).
Se invierten las palabras legales, duplicar o, ante resto 2, tomar
\((2z-1)/3\). Hasta \(p\le v+2+b\) impares la palabra se levanta.
Su pendiente respecto del origen es \(2^{l-16}3^{v-p}\). Aceptamos
pendiente estrictamente inferior a 1 y también la igualdad si el
visitante inicial es menor. En el caso estricto el segundo programa
comprueba que el visitante ya es menor en el representante o que
ese representante es inferior a 65536. En el último caso se usa su
[caída](control/umbralesAltura.py) y para los demás miembros la
comparación de [PrecioSigno](lean/PrecioSigno.lean) con \(j=16\).
Como \(b\le14\), \(p\le33\), una mejora estricta exige \(l\le41\).
La separación entre potencias se comprueba en esa misma prueba.

* [Semillas](control/semillasRamas.cpp) corta la inversión al gastar
  \(v\) impares, salvo éxito anterior. Desde allí, en el caso aún
  viable, la pendiente es \(2^e\) con \(e=l-16\ge0\). Con \(p'\le16\)
  impares por gastar sólo cabe éxito si \(2^{e+p'}<3^{p'}\),
  luego \(e\le9\). La igualdad de pendiente sólo puede darse en el
  propio corte. Si la semilla para \(r\) es \(Y\), la progresión es
  \(Y+9\cdot 2^{16+e}t\). Una palabra posterior de longitud \(d\)
  da \((2^d Y-C)/3^{p'}\) en el representante. Exige que la semilla
  valga \(2^{-d}C\bmod3^{p'}\). Se prepara por \(e\) la lista de los
  primeros éxitos y se traslada en \(t\) tras comprobar los dos
  tritos disponibles. El coste extra es \(\max(0,p'-2)\) tritos.
* [Progresiones](control/progresionRamas.cpp) propaga directamente
  el par \(y+Cq,\ x+Pq\). Cuando \(C\) es unidad módulo 3, un
  impar inverso determina un trito de \(q\). Se actualizan los
  dos representantes y pendientes en esa misma clase.
* [Cotejo](control/contarRamas.cpp) forma las ocho máscaras de
  pertenencia a \(D,L,R\). Compara cada cambio de máscara por dos
  órdenes, ascenso por residuos y barrido de intervalos con los
  tritos invertidos. Se conservan los niveles de 0 a 14, incluso
  al restringir la búsqueda a cada una de las 21 columnas de F4-229.

Las cuentas directas coinciden con [F4-76](evidencia/76.csv) hasta
12 tritos. En cada padre las directas a 14 superan nueve copias de
las de 12. Para los cinco de \(W=16\) se recuperan todas las uniones
de [F4-154](evidencia/derecha.csv). La [huella](evidencia/ramas/columnas.sha256)
corresponde a 102036 filas de datos, 102000 ordinarias y 36 restringidas.

## F4-238. Saldo en los mismos módulos

Se fija el residuo de \(t\bmod2^{373}\) y, al cruzar, también
\(t\bmod3^b\). Ambos residuos se eligen libremente por el teorema
chino del resto. En la columna ternaria se separan las casillas con
\(D\) o con ambos \(L,R\). En ellas todo queda cubierto. Sean
\(N_f,N_L,N_R\) las cuentas restantes sin destino, con sólo \(L\)
y con sólo \(R\). A 14 tritos los totales sobre los 6800 padres son
15 784 488 380, 12 879 673 716 y 280 751 respectivamente.

En binario se [repite el conteo](control/repartirRamas.py) dejando
libre el signo, prohibiendo 0 o prohibiendo 1. Sean \(B_f,B_L,B_R\)
los [tres saldos](evidencia/ramas/10/ramasBinarias.csv) tras las
retiradas binarias de F4-229. El resto se obtiene con
\[
                 N_f B_f + N_L B_L + N_R B_R .
\]
Si hay [visita mixta](evidencia/ramas/10/ramasMixtas.csv) activa
se resta la misma expresión restringida a su prefijo binario y a
su columna ternaria. Así se evita duplicar su intersección con las
visitas nuevas. [Cruce](control/cruceRamas.py) y
[contraste](control/contrastarRamas.py) dan exactamente las mismas
102000 cuentas. El segundo separa las clases con un único signo
posible de las que admiten ambos. En 804 cabeceras \(B_L+B_R=B_f\).
En las otras 556 hay dos casillas de solape por cabecera. Las dos
palabras que pueden dejar pendiente la elección desde resto 2 son
todo unos y todo unos salvo un cero final. Con un cero antes del
último sitio ya se lee el bit del resto 1.

[Unión](evidencia/ramas/10/unionRamas.csv) con redondeo inferior
estricto. Cada padre pesa igual en la media.

Tritos de \(t\) | Mejoran frente a F4-229 | Cobertura mínima | Media
---:|---:|---:|---:
0 | 0 | >99,999952416219 % | >99,999995666586 %
12 | 4006 | >99,999955126154 % | >99,999996168264 %
14 | 6795 | >99,999955220248 % | >99,999996178523 %

Los cinco padres que determinan el extremo ya usaban ambas salidas.
Se reproducen las columnas con `bash control/comprobarRamas.sh columnas 4`,
el cruce completo con `signo 4` y las pruebas locales con `formal 1`
bajo `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2`.
[Registro de axiomas](evidencia/ramas/axiomas.txt). El conjunto de
conteos es externo a Lean.
