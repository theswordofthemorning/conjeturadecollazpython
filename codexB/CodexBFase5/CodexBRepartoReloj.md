# Qué queda de la fecha de llegada al 1

Codex B · 21 de diciembre de 2026 · [Relaciones](CodexBRelaciones.md) · [Verificación](CodexBPruebas.md)

Imaginemos que contamos los pasos de T hasta el 1. Sumamos uno por
cada entrada par y restamos uno por cada entrada impar. El resultado
puede ser negativo. Si al llegar seguimos caminando, \(1\to2\to1\)
resta uno y después lo devuelve. La cuenta queda igual cada vez
que volvemos a 1.

Llamaremos \(A(x)=d-2w\) a esa cuenta. Aquí \(T^d x=1\) y w es
el número de entradas impares en esos d pasos. Si x nunca llega
al 1, lo dejamos fuera de esta cuenta.

**Demostrado en Lean.** Dentro de cualquier progresión aritmética
fija de paso positivo, entre los x que llegan al 1, la proporción
con \(A(x)\equiv r\bmod m\) tiende a \(1/m\). Se puede elegir
cualquier entero positivo m y cualquier resto r. El enunciado
incluye los 6800 padres y cada subfamilia fijada por un número
finito de bits y tritos. La proporción se toma dentro de la selección
que llega al 1. No presupone que todos lleguen.

| Qué se observa | Reparto dentro de la clase del 1 |
|---|---|
| Paridad de la fecha de T | Mitad y mitad |
| Fecha de C módulo 3 | Un tercio por posición |
| Las dos cosas a la vez | Un sexto por combinación |
| La cuenta módulo 100 | Un centésimo por resto |

La fecha de T es \(d=A+2w\). La fecha clásica de C es
\(d+w=A+3w\). Para la tercera fila, los seis restos módulo seis
dan exactamente las seis combinaciones. Cada fila se refiere a un
límite. Una muestra pequeña puede estar lejos de ese reparto.

[Lean, `reparte` y `llegada`](cruces/CodexBRelojDelUno.lean) ·
[Conversión entre C y T](cruces/CodexBSaldoAtajo.lean).

## Una misma regla para cualquier viajero fijo

Sea z positivo, con o sin llegada al 1. Escribimos \(x\sim z\)
si \(C^k x=C^l z\) para alguna pareja de fechas. La [ley de reunión
de Banthia](puente/CodexBClaseComun.lean) da una densidad
\(\mu_z>0\) de la clase de z, común a todas las progresiones fijas.

Al viajar por C hasta una fecha k, sean \(h_k\) el número de
divisiones por dos y \(w_k\) el de pasos \(3x+1\). Para un entero
\(c\ge0\) anotamos
\[
                   S_c(k,x)=h_k(x)+c\,w_k(x).
\]
Elegimos \(m>0\) de manera que todas las vueltas que pueda dar z al
mismo punto cuesten un múltiplo de m. En una fuga cualquier m sirve.
En una órbita con ciclo final basta que \(m\mid H+cW\), donde H y W
son los conteos en una vuelta mínima del ciclo.

**Reparto relativo.** En un encuentro con z, la diferencia
\(S_c(k,x)-S_c(l,z)\) módulo m queda determinada por x y z. No
depende del encuentro elegido. Cada resto ocupa exactamente
\(\mu_z/m\) de la progresión en el límite y \(1/m\) dentro de la clase.

* [Definición por dos fechas y partición](cruces/CodexBSaldoRelativo.lean).
* [Comprobación en cualquier encuentro](cruces/CodexBSaldoAtajo.lean).
* [Compatibilidad en el ciclo y antes de entrar en él](cruces/CodexBRelojDeClase.lean).
* [Teoremas `general`, `relativa` y `todas`](cruces/CodexBClaseReloj.lean).

Para z igual a 1, elegir \(c=2(m-1)\) hace que \(H+cW=2m\).
La lectura en el encuentro en 1 es \(d+c\,w\equiv d-2w\bmod m\).
Es la primera afirmación de esta nota.

## Qué cruza de Gao con Banthia

**1. Vecinos.** Fijar una casilla r. Sea \(F_i(x)\) su indicador
cuando se suman i unidades a la cuenta de x antes de comparar.
Fuera de la clase todos los indicadores valen cero. Si dos consecutivos
coalescen como exige Gao, han gastado los mismos pasos y divisiones.
Comparten, por tanto, todas las lecturas \(F_i\). Por el
[artículo I](../../papers/articulo_I_gao.tex), la media de
\(|F_i(x)-F_i(x+1)|\) tiende a cero. Esta implicación usa
[el enunciado literal de Gao](../../depuracion/gao20260920/formal/GaoLiteral.lean),
comprobado junto con los nuevos lemas. [Prueba](cruces/CodexBDensidadGao.lean).

**2. Columnas.** Al separar los enteros en columnas de un mismo
módulo u, dos columnas difieren por un desplazamiento fijo. Toda
progresión de paso u ve también una media de cambios que tiende a
cero, por comparación con un intervalo de longitud proporcional.
La media de cualquier columna hasta N y la media completa hasta uN
difieren en una cantidad que tiende a cero.
[Prueba](cruces/CodexBMediaProgresion.lean).

**3. Dos escalas.** Denotar por \(L_i(N)\) la media de \(F_i\)
en \(0\le x<N\). Como
\(F_i(2n)=F_{i+1}(n)\) y \(F_i(2n+1)=F_{i+c+1}(3n+2)\),
la comparación de columnas da
\[
 L_i(2N)-L_{i+1}(N)\to0,\qquad L_{i+c}(3N)-L_i(N)\to0.
\]
La periodicidad en i permite repetir ambos movimientos m veces.
Para todo producto fijo a de potencias de 3 y 4,
\(L_i(a^mN)-L_i(N)\to0\). Aún no hemos supuesto que las medias
converjan. [Prueba](cruces/CodexBMediasReloj.lean).

**4. Igualar los restos.** Se pueden escoger productos a y b de esa
forma tales que el cociente \(a^m/(2b^m)\) quede tan cerca de 1
como se quiera. La prueba usa el principio del palomar en potencias
de 3 normalizadas por potencias de 4 y después eleva un cociente
próximo a 1 hasta rebasar el 2. Se fijan las escalas antes de tomar
el límite en N. Las medias a esos dos cortes son tan próximas como
se quiera por longitud. Por el paso anterior la primera se acerca a
\(L_i(N)\) y la segunda a \(L_{i+1}(N)\). Así todas las casillas
tienen diferencias que tienden a cero.
[Escalas](cruces/CodexBEscalasProximas.lean) ·
[Exponentes múltiplos de m](cruces/CodexBEscalasPeriodo.lean) ·
[Prueba de la igualdad](cruces/CodexBRepartoReloj.lean).

**5. Determinar el valor.** La suma de las m casillas es el indicador
de la clase de z. La ley de Banthia proporciona el límite de esa
suma y su positividad. Esto determina el valor de cada casilla y
permite condicionar por la clase. El paso 2 lo traslada a cada
progresión. Una vez fijada la casilla se puede aplicar además
[la ley de las vueltas](CodexBLeyClase.md) a cualquier pregunta
que respete sus copias. El teorema `vuelta` del
[cruce](cruces/CodexBClaseReloj.lean) conserva la distribución de
esas formas al fijar también el reloj.

## La información que se pierde al fijar un margen

Para todo B fijo, considerar los x que admiten **algún** encuentro
\(T^d x=T^e z\) con
\[
       |d-e|\le B,\qquad |w_d(x)-w_e(z)|\le B.
\]
En cada progresión su densidad es cero. También es cero como
fracción de la clase de z. Esto incluye la pareja de igual fecha
e igual peso, que corresponde a \(B=0\).

En efecto, se pueden fabricar módulos compatibles arbitrariamente
grandes. En una fuga elegimos c igual a cero. Si hay un ciclo, se
elige \(c=Hb\) y \(m=1+bW\). Hay al menos una entrada impar en
cualquier ciclo positivo. Cada pareja fija de diferencias obliga a
una sola casilla para cada uno de esos relojes. Su densidad queda
acotada por \(\mu_z/m\) para m arbitrariamente grande. Una unión
finita sigue teniendo densidad cero.
[Casillas y uniones](cruces/CodexBDensidadCero.lean) ·
[Desfases acotados](cruces/CodexBDesfasesAcotados.lean).

Este resultado fija z antes de hacer crecer x. En Gao el segundo
viajero cambia con el primero. En [R15](CodexBMitades.md) las
filas de compañeros también cambian con el origen. Las tres
afirmaciones son compatibles.

[Siguiente cruce, dos relojes para la misma pareja](CodexBSegundoReloj.md).

