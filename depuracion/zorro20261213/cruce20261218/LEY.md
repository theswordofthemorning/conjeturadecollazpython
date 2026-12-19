# La ley de los mínimos de reunión

[Dos métodos](LECTURA.md) · [Subfamilias](SUBFAMILIAS.md) · [Visitas](VISITAS.md) · [Lector](VELOCIDAD.md)

Para \(x>0\) sea \(m(x)\) el menor positivo \(m\) tal que
\(C^i x=C^j m\) para dos fechas \(i,j\ge0\) del mapa clásico.
Existe por buen orden y puede ser menor que todos los valores visitados
por el propio x. Una clase de reunión tiene un único mínimo.

## A qué parcela se atribuye cada observación

Para toda propiedad F de los naturales existe \(\mu(F)\) tal que en
**cada progresión fija** \(x=ui+r\), \(u>0,r\ge0\),

\[
 \frac1N\#\{i<N:x>0,\ F(m(x))\}\ \longrightarrow\ \mu(F).
\]

Como la propiedad es constante en cada clase, se aplica la densidad
común de Banthia. La positividad de [Victus 2](../victus2_20261218/lean/Masas.lean)
implica que \(\mu(F)>0\) exactamente cuando hay un mínimo real que
cumple F. Para \(p_m=\mu(\{m\})\), el soporte está formado precisamente
por los mínimos de clase. En particular \(p_1\) es la densidad de quienes
llegan a 1. Véase [LeyMinimo](lean/LeyMinimo.lean).

Poner \(M=589824\), \(R\) el [conjunto de 6.800 restos](../padres_tres_20261215.txt)
y \(\lambda_r=\mu(\{m:m\bmod M=r\})\).
[PadresCompletos](lean/PadresCompletos.lean) prueba

\[
 p_1+\sum_{r\in R}\lambda_r=1,\qquad
 \lambda_r=0 \ \Longleftrightarrow\
 \text{cada miembro de }r+Mt\text{ se reúne con un menor}\quad (r\in R).
\]

El subíndice r corresponde al **mínimo**. Por ejemplo, se puede preguntar
por la carga de 212383 observando exclusivamente los pares. Todos los pares positivos tienen socio menor. Para medir la carga
del piloto aún hay que preguntar por sus mínimos de clase. La razón es que tener un socio menor depende del lugar
en que se empieza dentro de la clase.

## La serie no pierde peso en el infinito

Si \(m(x)\ge H\), todas las visitas de x se mantienen por encima o a
la altura de H. [Cola](lean/Cola.lean) toma
\(H_k=2^{312(k+40)}\) y usa la evasión de Victus 2. Entre los primeros
N naturales hay a lo sumo \(N2^{-k}\) orígenes de clases con
\(m(x)\ge H_k\). Así, uniformemente en F, para \(H\ge H_k\),

\[
 0\le\mu(F)-\mu(F\cap[1,H))\le 2^{-k}.
\]

La aditividad finita y este control de la cola dan
\(\mu(F)=\sum_{m\in F}p_m\) y \(\sum_m p_m=1\) en
[SerieClases](lean/SerieClases.lean), con `HasSum`.
La serie describe los pesos. Para estimarlos se necesita otro argumento,
como el [lector de dos relojes](VELOCIDAD.md). Las cotas inferiores en
función de un mínimo concreto van en [Tronco](TRONCO.md).

## Qué se puede truncar en las alturas del artículo

En una trayectoria que visita \([1,2^R)\) se cumple \(m(x)<2^R\),
incluso si nunca se observa el mínimo. Se aplica la [criba por
subfamilias](SUBFAMILIAS.md) a los candidatos con \(n=R-19\).
La lista puede contener falsos candidatos y valores más altos que el
corte. Al calcular la suma parcial se filtra por \(m<2^R\).
Un falso candidato tiene peso cero.

| R | Tamaño de la lista, menor que | Masa estrictamente superior a | Error uniforme menor que |
|---:|---:|---:|---:|
| 547 | \(2^{508}\) | 99,9021760 % | 0,000978240 |
| 565 | \(2^{525}\) | 99,9429002 % | 0,000570998 |
| 640 | \(2^{596}\) | 99,9842924 % | 0,000157076 |

Las tasas proceden del control de [visitas](VISITAS.md), y los
tamaños de los recuentos enteros de la criba. Para cualquier F el error
es la masa omitida que satisface F, acotada por la masa total omitida.
En Lean se usa `Raices.error` de [CorteLey](lean/CorteLey.lean) junto con
`perdida` y `Letras.recontar`. El caso 547 se da también combinado como
`Letras.error_fino`.

Para trasladar estos porcentajes a llegada al 1 bastaría certificar
un socio menor para cada candidato \(1<m<2^R\). La implicación se
formaliza en [Cruce](lean/Cruce.lean), [CruceLetras](lean/CruceLetras.lean)
y [ReduccionFina](lean/ReduccionFina.lean). Resolver esa lista finita
sigue pendiente. Por separado, los porcentajes de [subfamilias](SUBFAMILIAS.md)
sí garantizan un socio menor a cada miembro de las casillas retiradas.
Las dos tablas tienen denominadores distintos.
