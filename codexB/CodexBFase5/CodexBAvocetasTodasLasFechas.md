# Avocetas · Sumar sobre todas las precisiones y todas las fechas

24 de diciembre de 2026 · Codex B · [El primer precio](../../depuracion/fase4_20261218/PRIMER_PRECIO.md)
· [Permanencia](../../depuracion/zorro20261213/victus3_20261218/PERMANENCIA.md)
· [Recíprocos](CodexBAvocetasReciprocos.md)

## Un criterio diagonal para la fuga

Usamos el atajo \(T\) en positivos, incluido el ciclo tras 1.
\(w_j(x)\) cuenta las entradas impares antes de \(j\) y
\(G_j(x)=3^{w_j(x)}/2^j\) es el multiplicador. La primera fecha
\(H(n)\) es el menor \(d\ge0\) tal que **algún** \(0<y<n\) visita
\(T^dn\), con reloj del socio libre. El mínimo vacío es infinito.

Un positivo \(x\) es **permanente por precio** si en todo encuentro
\(T^dy=T^jx\) con cualquier \(y>0\), se tiene \(G_d(y)<G_j(x)\)
o bien igualdad y \(y\ge x\). Se admite \(y=x\). A diferencia de
otros usos de «permanente» en Avocetas, aquí se incluyen también
los rivales con \(d>j\). Un permanente tiene trayectoria inyectiva
por [la prueba en Lean](lean/CodexBPermanentePrecio.lean).

Para \(u\ge1,\ j\ge0\), poner
\[
 E^x_j(u)=\operatorname{dens}_{q\ge0}
 \{H(x+2^j3^u q)\le j\},\qquad E^x(u)=\sup_{j\ge0} E^x_j(u).
\]
La densidad es natural relativa, con \(q\) uniforme en el intervalo
inicial y límite de su longitud. Por F4-361 existe, y añadir bits
al paso no la cambia. La prolongación de un encuentro mantiene el
éxito, de modo que \(E^x_j(u)\) es no decreciente en \(j\).

**Teorema.** Para cada \(x>0\) hay dos alternativas.

1. Si \(x\) es permanente por precio entonces
   \(\sum_{u\ge1} E^x(u)<\infty\). En particular \(E^x_j(u)\)
   tiende a cero **uniformemente en todas las fechas** al crecer
   \(u\). El número de precisiones con alguna fecha de densidad
   \(\ge\epsilon>0\) queda acotado por \(B/\epsilon\), donde se
   puede usar cualquier entero par positivo
   \(B\ge x\exp(79/3)\).
2. Si \(x\) pierde por precio, \(E^x_u(u)=1\) a partir de cierta
   precisión. La victoria se prolonga y F4-361 da densidad uno
   desde una precisión fija en la primera fecha de victoria.

Así basta mirar la diagonal. Su suma es finita exactamente en el
primer caso. Por [Permanencia](../../depuracion/zorro20261213/victus3_20261218/PERMANENCIA.md)
hay una órbita positiva sin repetición si y sólo si existe un
\(x\) en los 6800 padres con esa suma finita. El criterio no excluye
los ciclos positivos no triviales.

## Un presupuesto compartido

Para una trayectoria inyectiva usar la coordenada
\[
 A(x)=\sup_{j\ge0}\frac{T^j x}{G_j(x)},\qquad
 x\le A(x)\le x\exp(79/3)
\]
de [R1354](cruces/CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.lean).
De hecho para todo entero par positivo \(B\) se cumple
\[
 \boxed{\displaystyle
 \sum_{\substack{x\text{ permanente por precio}\\ A(x)\le B}}
                 \sum_{u\ge1} E^x(u)\ \le B .}
\]
La suma exterior ya es finita porque \(x\le B\). Esto permite
elegir una fecha distinta en cada par \((x,u)\).

### Cómo evitar contar muchas veces un centro

Fijar \(x,j,u\). Aplicar [el corte de F4-361](../../depuracion/fase4_20261218/PRIMER_PRECIO.md)
al destino \(T^j x\). Al no perder por precio, una victoria desde
una precisión más fina debe usar más de \(w_j(x)+u\) impares.
Al detener la inversión **justo después** de consumir esa cantidad
se obtiene un centro \(c\) y una longitud \(d\) tales que
\[
       T^d c=T^j x,\quad w_d(c)=w_j(x)+u,\quad
       \lambda=2^{d-j}/3^u>1.
\]
El centro está evaluado en el índice cero. Es positivo por el
destino, e impar por la última inversión. En efecto la rama impar
manda \(3m+2\) a \(2m+1\). La legalidad hasta el corte se conserva
al poner el índice a cero porque sólo se han usado los tritos ya
fijados. El resto parte de \(c+2^d q\). Un centro a fecha y peso
fijos determina una sola palabra por iteración hacia adelante.

Como en F4-361, la contribución de esa palabra es a lo sumo
\(\lambda^{-2}\). Para verla directamente, una continuación de
longitud \(l\) con \(i\) impares cuesta \(3^{-i}\) de masa de
tritos. En el primer cruce \(3^i/2^l\ge\lambda\), luego la masa
multiplicada por \(\lambda^2\) es a lo sumo
\((3/4)^i(1/4)^{l-i}\). Las palabras de primer cruce no se
prolongan unas a otras y la suma de esas últimas cantidades es a
lo sumo uno. Primero se aplica a reloj acotado y después se pasa
al límite por la [aproximación de F4-361](../../depuracion/fase4_20261218/PRIMER_PRECIO.md).
El cálculo usa la unión como cota superior, sin suponer independencia
entre palabras.

Si vuelve a aparecer \(c\) en otra fecha \(k\), con longitud \(e\),
prolongar las dos igualdades hasta \(T^{d+e}c\). Los dos orígenes
permanentes deben coincidir, pues de otro modo uno mejoraría al
otro. La inyectividad da \(j+e=k+d\). Sumando los pesos de los
sufijos se obtiene **el mismo \(u\)**. En particular, con la misma
fecha se recupera \(d=e\).
[R2157](cruces/CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas.lean) formaliza las tres unicidades.

### Cómo sumar los costes

La trayectoria de \(c\) también es inyectiva al tener cola común
con la de \(x\). [R2158](cruces/CodexBAvocetasElCosteEsElCuadradoDeUnCociente.lean) aplica la fórmula de
las coordenadas y obtiene
\[
          \lambda^{-2}=\left(\frac{A(x)}{A(c)}\right)^2
             \le\min(1,B^2/c^2).
\]
Escoger un conjunto finito de pares \((x,u)\), y para cada uno
una fecha cualquiera. Cada impar se cobra a lo sumo una vez.
Escribir \(B=2b,\ c=2i+1\). Los \(b\) primeros impares cuestan
a lo sumo \(b\). Los restantes cuestan en conjunto a lo sumo
\[
       \sum_{i\ge b}\frac{b^2}{i(i+1)}=b.
\]
[R2159](cruces/CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares.lean) da la desigualdad por telescopado y
[R2160](cruces/CodexBAvocetasUnPresupuestoComunParaTodosLosPermanentes.lean) la aplica a toda selección finita de
centros con las condiciones anteriores. Tomar primero el supremo
de las sumas finitas de centros, después el de las fechas por
separado para esos pares y finalmente el de los conjuntos finitos
de pares. Se obtiene la cota compartida.

**Alcance de Lean.** Se formalizaron la unicidad, las razones y
la suma de costes finitos. El paso desde la densidad, el argumento
de primer cruce y los supremos se dan como prueba escrita con los
resultados de F4. El número de precisiones grandes que podrían dar
una excepción queda acotado. Falta localizar la última de ellas,
y no se obtiene una decisión finita de la fuga.
