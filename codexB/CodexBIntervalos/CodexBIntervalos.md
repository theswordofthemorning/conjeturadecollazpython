# Codex B · Frecuencia uniforme en intervalos de tritos

[Elección de centros en F4-314](../../depuracion/fase4_20261218/CIMAS_PRECIO.md)
· [Árbol de F4-266](../../depuracion/fase4_20261218/ARBOL_COMUN.md)
· [Cota a toda precisión suficientemente alta con un barrido externo](../CodexBEntornos/CodexBEntornos.md)

**Prueba escrita con lemas en Lean**. F4-314 garantiza que casi toda
precisión suficientemente avanzada deja libre una fracción tan próxima
a uno como se quiera. Se puede dar una cota efectiva para cualquier
intervalo de precisiones, independientemente de su punto de partida,
sin una tabla de verificación de convergencia.

* Raíz → los 6800 padres \(x=r+589824t\) → subfamilias
  \(t=t_0+3^{u-2}q\) de los [representantes de F4-118](../../depuracion/fase4_20261218/evidencia/118.csv),
  con \(u\ge2\). En cualquier bloque de \(10^{33}\) precisiones
  consecutivas, la fracción media de q que conserva a la vez las
  bandas libres a toda precisión en los 6800 supera **0,843**.
  Por tanto en más del 68,6 % de esas precisiones la fracción supera
  la mitad. El conjunto de q puede cambiar con u.
* Raíz → padre 27 → subfamilia de 29 bits y \(u-2\) tritos de t,
  \(t=2^{29}3^{u-2}q\). A fecha 45, cualquier intervalo de
  **554775** valores de u tiene fracción media superior a la mitad.
  En la fecha 16, sin los 29 bits, bastan **84663593**.

Los intervalos son cotas superiores, muy amplias. La información
se refiere a la persistencia de la dificultad a fecha fija.
No se añade cobertura a 373 bits. En u = 373 el recuento específico
de F4-266 da una cota mejor.

## 1. Ley y fórmula general

Usar \(Tz=z/2\) en par y \((3z+1)/2\) en impar, también tras 1.
Sea \(w_i\) el número de entradas impares antes de i.
Fijar \(x>0,\ j\ge16,\ Z=T^j x>2,\ W=w_j(x),\ 3^W>2^j\),
\(A=2^j(Z+1)/3^W\). Supóngase \(S_\infty\) en ese entero a fecha j.
Es la ausencia de pase a cualquiera de las bandas de F4-314 a toda
precisión. Para \(u\ge1\), denotar por \(\mu_u\) la medida de Haar
ternaria, de masa total uno, de los q que conservan esa condición
en \(x+2^j3^u q\). Cada violación se decide en un prefijo finito.

Fijar \(L\ge1\). Sea \(\eta>0\) cualquier cota inferior para
\[
   \left|2^k/3^r-1\right|,\qquad k\in\mathbb Z,\quad 1\le r\le L.
\]
Por ejemplo, \(\eta=3^{-L}\) sirve, separando el caso de k negativo.
Sea H el primer \(h\ge0\) con \(4(2/3)^h\le (Z+1)\eta\). Poner
\(B=0\) si \(H=0\) y \(B=8(Z+1)3^{H-1}\) en otro caso. Entonces
para **todo** \(b,N\ge1\)
\[
 \frac1N\sum_{u=b}^{b+N-1}(1-\mu_u)
 \le \frac{2A}N\left(1+\frac{N-1}{L+1}+\frac4\eta+B\right).       \tag{1}
\]
También vale \(B\le512/((Z+1)^2\eta^3)\). En efecto para \(k=H-1\)
se tiene \((Z+1)^3\eta^3<64(2/3)^{3k}\) y \(8^k\le9^k\).
Tomando \(L=\lfloor(\log_3 N)/4\rfloor\) y \(\eta=3^{-L}\) para
N grande, la pérdida media es \(O(A/\log N)\) de manera uniforme en b.
En particular las precisiones de pérdida al menos una constante
positiva dada tienen densidad superior de Banach cero.

Para una lista finita de orígenes se suman los lados derechos y se
usa la misma variable q. Si el resultado es menor que \(\epsilon<1\),
algún \(u\in[b,b+N)\) deja fracción conjunta superior a
\(1-\epsilon\). A precisión b basta restringir
\(q=3^{u-b}q'\). Por tanto también **en cada b** la fracción conjunta
es mayor que \((1-\epsilon)3^{1-N}\). Para b = 0 se puede usar el
bloque de 1 a N y el factor \(3^{-N}\). Es una cota muy pequeña y
explícita. El argumento no necesita independencia entre representantes.

## 2. Una misma suma en los dos tipos de paso

Como en F4-314 y en [el corte en impar](../CodexBEntornos/CodexBEntornos.md#2-cortar-la-inversión-y-conservar-los-primeros-k-pasos),
cada exclusión en q se atribuye a un centro con y entero positivo
impar, d pasos y \(h\ge0\) tales que
\[
    w_d(y)=W+h+u,\quad V=T^d y=3^h(Z+1)-e,\quad 1\le e\le2^h,
    \qquad \lambda=\frac{2^{d-j}}{3^u}>1 .
\]
Su contribución es a lo sumo \(\lambda^{-2}\). Se corta al consumir el
último impar de la inversión permitida, de donde y es impar. Para lo
que resta se suman las palabras inversas del primer cruce de ganancia
\(\lambda\). La probabilidad de legalidad de una palabra con i impares
en l pasos multiplicada por su ganancia al cuadrado es
\((3/4)^i(1/4)^{l-i}\). La suma en el primer cruce es a lo sumo uno.

Para s entero no negativo agrupar los centros con
\(2^s\le\lambda<2^{s+1}\). Poner \(C=A2^s\) y fijar y. A lo largo de
su órbita escribir
\[
 R_i=2^i/3^{w_i(y)},\qquad P_i=R_iT^iy,\qquad Q_i=4P_i+R_i.
\]
Tanto \(P_i\) como \(P_i+R_i\) son no decrecientes. Además
\[
                    Q_{i+1}-Q_i=R_i                                 \tag{2}
\]
en **cada** paso. En par se duplica R y P queda fijo. En impar R pasa
a \(2R/3\) y P aumenta en \(R/3\).

Para un centro de esta escala se tiene
\[
       C\le D_d:=A\lambda=R_d3^h(Z+1)<2C,\qquad
       P_d=D_d(1-\delta_d),\qquad \delta_d=e/(3^h(Z+1)).
\]
Así \(y+1\le P_d+R_d\le D_d<2C\). Hay a lo sumo C posibilidades para
y porque \((y+1)/2\) es entero positivo. En la escala, d determina u
pues dos u distintos darían cocientes de razón al menos tres. El peso
determina h. Las fechas se ordenan igual que las precisiones, pues si
d aumenta y u no aumenta, el cociente al menos se duplica. Hay por tanto
una última fecha m cuando hay algún centro en el intervalo fijado.

## 3. Contar los ajustes grandes y los pequeños

Por (2)
\[
      \sum_{i=0}^{m}R_i = Q_{m+1}-Q_0 <(4V_m+2)R_m< 8C.
\]
Si \(\delta_d>\eta/4\), necesariamente \(h<H\). Cuando \(H>0\),
cada una de esas fechas aporta \(R_d\ge C/(3^{H-1}(Z+1))\).
Por tanto hay a lo sumo B centros de este tipo, aun si y visita
varias veces el mismo sitio.

Ordenar los demás centros por d. Si dos consecutivos difieren en
a lo sumo L tritos, la separación de los cocientes implica
\(\lvert D_{d'}-D_d\rvert\ge C\eta\). Ambos errores \(D-P\) están
entre 0 y \(C\eta/2\). Como P es no decreciente, el salto sólo puede
ser hacia arriba y \(P_{d'}-P_d\ge C\eta/2\). Hay a lo sumo
\(4/\eta\) de esos saltos, pues \(0<P_d<2C\). Los demás consumen
cada uno al menos \(L+1\) precisiones. Contando el primero, la suma
de las dos clases queda acotada por el paréntesis de (1).

Se multiplica por C orígenes posibles y \(4^{-s}\) de masa máxima
por centro. La suma geométrica sobre s da \(2A\). Dividir por N
demuestra la fórmula. En particular se evita suponer que una órbita
individual escape o que toda órbita termine.

## 4. Controles y alcance de Lean

**Demostrado en Lean**. [Variación](CodexBVariacion.lean) prueba (2),
la monotonía de P, la suma telescópica y su techo. [Escalas](CodexBEscalas.lean)
prueba la monotonía de \(P+R\), la cota para y impar, el orden de u
y el recuento de fechas marcadas con \(h<H\). [Separación](CodexBSeparar.lean)
prueba la desigualdad cúbica, el aumento de P y el recuento de la
lista de ajustes pequeños dadas esas hipótesis. [Axiomas y reproducción
con leanchecker](CodexBLean.txt). La aplicación a centros, la separación
diofántica, la medida, la suma en escalas y los ejemplos son externos
a esta formalización.

**Cálculo racional externo**. [Script](CodexBIntervalos.py) y
[resultados](CodexBIntervalos.txt). Para 27 en 16 y 45 se ensayan las
potencias de dos vecinas de cada \(3^r\) hasta L = 305 o 664. El
segundo caso usa el [mínimo de F4-313, fila 24](../../depuracion/fase4_20261218/evidencia/cimas/minimos.csv).
La fila 27 a fecha 16 y las otras 6799 usan la condición de F4-266.

Para los 6800 se usan \(L=65470613320,\ \eta=7302291/10^{18}\).
Escribir \(\rho=\log_2 3\). Las fracciones
\(a/b=93328606422/58883794651\) y \(c/d=10439860591/6586818670\)
rodean a \(\rho\), con \(bc-ad=1,\ b+d=L+1\). La escritura entera
\((k,r)=m(a,b)+n(c,d)\) tiene coeficientes de signos contrarios o uno
nulo para \(1\le r\le L\). Por tanto
\(\lvert k-r\rho\rvert\ge\min(b\rho-a,c-d\rho)>2\eta\).
Se usa \(1-2^{-t}\ge t/2\) en \([0,1]\) por concavidad y luego
monotonía. Para certificar logaritmos se suman los primeros 120
términos de \(2\sum_{i\ge0}v^{2i+1}/(2i+1)\), \(v=(x-1)/(x+1)\),
y se acota la cola por \(2v^{241}/(1-v^2)\).
El control calcula (1) fila a fila y también agrupando costes.

```bash
b="$lab/codexB/CodexBIntervalos"
python3 -I -B "$b/CodexBIntervalos.py" --evidencia "$lab/depuracion/fase4_20261218/evidencia"
python3 -I -B "$b/CodexBFormal.py" --mathlib ~/trabajoB/mathlib --laboratorio "$lab"
```
