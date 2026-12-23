# Qué tendría que cumplirse para que las V se repitan siempre

Omar Said y Codex B · 22 de diciembre de 2026 · R162–165  
[De lo infinito a lo finito](CodexBDeLoInfinitoALoFinito.md) · [Red de 45](CodexBRedFuncional.md) · [Inducción sobre el mapa](CodexBMapaRecurrente.md)

Omar propuso invertir la pregunta. Se impone de antemano que un
tramo formado por varios patrones vuelva a empezar idéntico,
se deducen las condiciones y se intenta romperlas. El orden es
importante. Primero se averigua qué bastaría para repetirlo por
inducción. Después se contrasta la fórmula con realizaciones reales.

**Resultado.** Un dibujo cerrado de la red, por largo y mezclado que
sea, admite a lo sumo un viajero inicial que lo repita indefinidamente
en la fase indicada. Una cuenta finita lo decide. El mismo dibujo
admite viajeros que lo repiten exactamente una, cien o cualquier
cantidad positiva finita de veces y luego llegan al 1.

## Cómo leer la prueba en tres casos

Se usa el atajo \(T(x)=x/2\) en un par y \(T(x)=(3x+1)/2\) en un
impar. Continúa después del 1. Una unión se da aquí en el punto de T.
En la V clásica de un paso par y uno impar, el vértice antes del atajo
es el doble de ese punto.

Cada fila recorre la secuencia de padres indicada y vuelve a la
etiqueta inicial. Una vuelta manda la primera unión \(z\) a
\((3^Pz+B)/2^L\). Para volver al mismo número se necesita
\((2^L-3^P)z=B\).

| Padres en orden, antes de regresar | Paridades desde la unión | L | P | B | Resultado |
|---|---|---:|---:|---:|---|
| 159 | 01 | 2 | 1 | 2 | \(z=2\), cierra con el viajero 159 |
| 246943, 240255 | 10101 | 5 | 3 | 37 | \(z=37/5\), no entero |
| 28699, 36123, 481051 | 111101 | 6 | 5 | 227 | \(z=-227/179\), fuera de los positivos |

Un ejemplo de la tercera fila empieza en un viajero de **211 cifras**
del padre 28699. Se observaron cien vueltas completas, cada una con
crecimiento al comparar la misma fase. El primer desacuerdo de
etiquetas aparece al enlace 301, contando desde cero. El viajero
inicial llega por primera vez al 1 en el paso 4287 de T. La rama
intermedia puede bajar durante el bloque.

**Recuento exacto.** [Enteros completos y comprobaciones](evidencia/CodexBVueltasDeUves.txt)
y [lector reproducible](control/CodexBVueltasDeUves.py). En cada ejemplo
se cotejó el último ganador y el relevo con el árbol inverso literal,
sin usar la tabla a 16 para ese contraste. Las cien vueltas se
recorrieron comparando todas las fechas, pesos, padres y etiquetas.
Se comprobó aparte la llegada al 1 paso a paso. Los números de la
tabla son controles del lector. Los teoremas generales que siguen
están demostrados en Lean.

```sh
python3 -IB control/CodexBVueltasDeUves.py
python3 -IB control/CodexBVueltasDeUves.py 159 1 --copias 10
python3 -IB control/CodexBVueltasDeUves.py 1702115337077872568489091907809830497492246294555 3 --copias 100
```

La opción `--copias` fabrica una realización exacta de la longitud
solicitada. Puede ser otra realización de la misma longitud que la
del control.

## R162 · Una sola etiqueta por punto de unión

Raíz → uno de los 6800 padres \(P_r(t)=r+589824t\) → subfamilia.
Sea \(w\) un viajero, \(F(w)\) el viajero que recibe el relevo,
\(k=k(w)\) la primera fecha que pierde w y \(j=j(w)\) la edad con
que llega el ganador. Escribimos \(p=p_k(w)\) y \(q=p_j(Fw)\) para
sus respectivos números de impares. Entonces

\[
 z(w)=T^kw=T^j(Fw),\quad H=589824\cdot3^{45}=2^{16}3^{47},\quad
 E(w)=z(w)\bmod H,\qquad D(w)=589824\cdot2^k3^{45-p}.
\]

* El entero \(z(w)\) identifica al viajero que entrega la rama.
  La [unicidad](cruces/CodexBResiduoDeLaUve.lean#L21) usa la
  preimagen lateral única en la capa del ganador.
* El resto \(E(w)\) conserva el padre, las dos fechas y los dos
  pesos. Para \(n\ge0\), sustituir \(w\) por \(w+D(w)n\)
  [suma \(Hn\) a la unión](cruces/CodexBResiduoDeLaUve.lean#L62).
  También vale [hacia abajo hasta el primer resto](cruces/CodexBBajarUnaUve.lean#L56).
  Para probarlo se transportaron [todos los competidores](cruces/CodexBTraduceGanador.lean#L30)
  con el descuento exacto de impares ya usados.
* Desde \(z(w)\) hasta \(z(Fw)\) transcurren
  \(\ell=k(Fw)-j(w)\) pasos reales y \(s=p_{k(Fw)}(Fw)-q\)
  impares. Se cuentan desde la unión. No basta restar los dos
  relojes de un viajero para fechar la siguiente unión.

Sea \(L\) la suma de los tiempos reales y \(P\) la suma de los
impares en \(d\) enlaces. Un dibujo consta de las **d+1 etiquetas**
\(E(w),E(Fw),\ldots,E(F^dw)\). Se conservan ambos extremos.
[Los relojes son propios del dibujo](cruces/CodexBTramosDeUves.lean#L45).
Para otro viajero x, sea mayor o menor, son equivalentes

\[
\begin{aligned}
 &\text{mismo dibujo de }d\text{ enlaces},\\
 &x\equiv w\pmod {D(w)2^L},\\
 &z(x)\equiv z(w)\pmod {H2^L}.
\end{aligned}
\]

[Demostración desde los dos extremos](cruces/CodexBCongruenciaDeTramos.lean#L77).
Al desplazar el índice de una V según la [regla de un enlace](cruces/CodexBDeUveAUve.lean#L75),
conservar la siguiente etiqueta exige exactamente \(2^\ell\mid n\).
Se elimina el factor impar \(3^s\). El dibujo completo corresponde a
una subfamilia a **\(k+L\) bits y \(45-p\) tritos** bajo su padre.
La profundidad ternaria queda fija aunque el tramo siga creciendo.
Se exhibe un módulo suficiente para definir la etiqueta, sin reclamar
que sea mínimo.

## R163 · Cuántas vueltas le quedan a este viajero

Se exige \(d>0\) y regreso de etiqueta \(E(F^dw)=E(w)\). Definimos

\[
       J=\frac{|z(F^dw)-z(w)|}{H}.
\]

Hay al menos \(r\ge1\) vueltas cuando la secuencia de etiquetas
repite el mismo bloque hasta el índice \(rd\) inclusive. El resultado
[exacto](cruces/CodexBVueltaDeUves.lean#L50) es

\[
 \text{al menos }r\text{ vueltas}\quad\Longleftrightarrow\quad
                       2^{(r-1)L}\mid J.
\]

Para obtenerlo se demuestra por inducción que también se repite
el reloj. Si \(J>0\), el máximo es
\(1+\lfloor\nu_2(J)/L\rfloor\), donde \(\nu_2\) cuenta los factores
de dos. Si \(J=0\), \(F^dw=w\). La misma fase se recupera y se puede
iterar. [Una periodicidad indefinida del dibujo equivale al retorno
del entero](cruces/CodexBLimiteDelBucle.lean#L46). En hasta 81
enlaces sólo puede cerrar así el 159, por la
[cota ya disponible](cruces/CodexBFugaEnLaRed.lean#L75).

## R164 · Una imitación puede durar tanto como se pida

Fijemos la primera vuelta. Para \(w_b=w+D(w)2^L b\),
[el extremo se desplaza](cruces/CodexBTramosDeUves.lean#L60)
en \(D(F^dw)3^P b=D(w)3^P b\). La separación **con signo**, dividida
por \(H\) en las uniones, pasa de \(\gamma\) a

\[
                 \gamma+(3^P-2^L)b.
\]

El coeficiente es impar. Para alcanzar r vueltas hay una
[única clase de b](cruces/CodexBCuantasVueltas.lean#L24)
módulo \(2^{(r-1)L}\). Para lograr **exactamente** r se puede
pedir que la expresión valga \(2^{(r-1)L}\) módulo \(2^{(r-1)L+1}\).
Queda una subfamilia a \(k+rL+1\) bits y \(45-p\) tritos.
En ella se puede imponer [cualquier viajero posterior](cruces/CodexBTrasLasVueltas.lean#L34)
o cualquier entero no divisible por 3, incluido el 1. El viajero
inicial y la fecha de la visita pueden superar cotas prefijadas.
La visita tardía no se afirma como primera visita.

Para cada r se puede cambiar de viajero. En la prueba de un ciclo
el viajero debe mantenerse fijo para todos los r.

## R165 · La prueba para todo el dibujo

El término B empieza en cero. Para la paridad \(e_i\) del paso i de
la ruta desde \(z(w)\), se actualiza
\(B_{i+1}=3^{e_i}B_i+2^i e_i\). Es [constante en el dibujo](cruces/CodexBConstanteDeLaVuelta.lean#L48).
Escribimos \(A=2^L\) y \(C=3^P\).

**Demostrado en Lean.** Hay un viajero de ese dibujo que repite
el bloque para siempre si y sólo si

\[
             P>0,\qquad A>C,\qquad (A-C)\mid B .
\]

Es único en la fase elegida. La parte delicada es suficiente por
la siguiente razón. El candidato \(z_*=B/(A-C)\) verifica
\((A-C)(z_*-z)=A(z'-z)\), donde \(z'=z(F^d w)\).
Como \(H\mid(z'-z)\) y \(A-C\) es coprimo con \(HA\), se sigue
\(z_*\equiv z\pmod {HA}\). Por R162 el candidato pertenece al
dibujo completo, incluso si es menor que la unión observada.
Se recupera el viajero y cierra. Véanse la
[compatibilidad automática](cruces/CodexBEnsayoDeCierre.lean#L31) y el
[criterio en ambas direcciones](cruces/CodexBEnsayoDeCierre.lean#L68).

Todavía se puede [cancelar la suma B](cruces/CodexBCuentaUnSoloSalto.lean#L32).
Bajo las dos primeras condiciones, \((A-C)\mid B\) equivale a
\((A-C)\mid J\). Del mismo entero J se leen tres cosas.

| Consulta sobre el dibujo cerrado | Cuenta |
|---|---|
| ¿Este viajero cierra? | \(J=0\) |
| ¿Cuánto dura la imitación cuando \(J>0\)? | \(1+\lfloor\nu_2(J)/L\rfloor\) |
| ¿Admite algún ciclo positivo en esa fase? | \(P>0,\ A>C,\ (A-C)\mid J\) |

Las dos primeras pruebas son sobre el viajero observado. La tercera
abarca **todos** los que comparten el tramo. La extensión de R163
respecto de Perdices está en los relojes de las V, el módulo H y
la equivalencia exacta para bloques mezclados. Véanse las afirmaciones
317, 321 y 322 del laboratorio sobre [repeticiones](../../depuracion/perdices20261007/REPETICIONES.md)
y [factores de paridad](../../depuracion/perdices20261007/PerdicesComplejidad.lean#L56).

[Qué hace falta para usar una sola lista finita](CodexBMapaRecurrente.md)
· [Cómo recuperar el candidato a partir de dos giros](CodexBDosRestosYUnaRuta.md)

