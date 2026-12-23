# Qué se conserva al tachar los factores 2 y 3

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Media](CodexBMediaUniforme.md) · [Resultado de GAO en el laboratorio](../../depuracion/gao20260920/formal/GaoLiteral.lean)

**R39, demostrado en Lean a partir de GAO.** Tomar dos expresiones
\(x+A n\) e \(y+B n\), con pasos enteros positivos y un mismo
índice n. Hay dos operaciones distintas.

1. Reducir cada expresión consumiendo las potencias de 2 según
   [la regla de la pizarra](CodexBPizarra.md). Si \(A=2^d a\) con
   a impar queda \(R=(T^d x,3^{w_d(x)}a)\).
2. Del paso de cada expresión quitar todos los factores de 2 y de 3.
   Si \(A=2^d3^u k\) con k primo con 6 queda k. Se obtiene el mismo k
   al quitar los factores de 3 del paso reducido.

| Comparación | Qué se puede concluir |
|---|---|
| Coinciden las dos formas reducidas | Se reúnen todas las parejas con un plazo común. |
| Las formas difieren y queda el mismo k | La proporción de casillas que se reúnen enteras tiende a uno. El tiempo medio de las parejas no está acotado. |
| Quedan k distintos | Para cada plazo D sólo hay finitos índices con reunión en ese plazo. |

En el último caso una cita en T antes o en D exige
\(n<6^D(\max(x,y)+1)\). Esto permite plazos crecientes. Por ejemplo,
aunque se suponga Collatz, en \(1+n,1+5n\) el tiempo de reunión
tendería a infinito. En \(1+n,2+n\) corresponde el caso intermedio.
En \(4+8n,5+8n\) se obtiene la misma forma.

## Qué quiere decir que se reúna una casilla

Escribir \(B=2^e b\) con b impar y fijar L bits de n, es decir,
\(n=r+2^L t\) para \(0\le r<2^L\). Se cuentan los r tales que
\[
 T^{d+L}(x+A(r+2^L t))=T^{e+L}(y+B(r+2^L t))
 \quad\text{para todo }t\ge0 .
\]
Basta comparar los destinos en \(t=0\) y los coeficientes de t.
Con el mismo k la cantidad dividida por \(2^L\) tiende a 1.
Con k distintos vale cero para todo L. Se puede probar con sólo
[L pasos en las formas reducidas](cruces/CodexBGaoRectas.lean).

La [clasificación completa](cruces/CodexBGaoNucleo.lean) también
dice que **basta un plazo D con aciertos en índices arbitrariamente
grandes** para que se dé el límite uno. En efecto, un acierto con
índice al menos \(6^D(\max(x,y)+1)\) obliga a igualar pendientes.
Tras cancelar las potencias de dos sólo pueden diferir por potencias
de tres. Esto fuerza la igualdad de k. Ningún resultado de densidad
decide por sí mismo qué ocurre con cada índice individual.

## Cómo interviene GAO

Sean \(F_D=2^D(1-\bar d_D)\) los fallos en el enunciado literal
de GAO, incluido el borde que queda fuera de su numerador.
Sea \(E_D(x,a;y,b)\) el número de fallos en las expresiones de
paso impar \(x+a n,y+b n\) tras D bits. Los pasos \(3^h k,3^j k\)
con k impar satisfacen
\[
 E_D(x,3^h k;y,3^j k)
 \le (x+y+2(h+j))F_D+(h+j)F_{D+1}.
\]
Dividir por \(2^D\) y aplicar GAO en las dos fechas da el límite.
La cota sirve para pasos y términos constantes fijos. Para cortes
pequeños o parámetros que crecen puede superar el bloque entero.

La prueba usa dos aristas entre vecinos.

* Cambiar x en uno cuesta a lo sumo \(F_D\). Al recorrer los
  \(2^D\) parámetros, \(x+a n\) pasa una vez por cada resto binario
  porque a es impar.
* Cambiar \(v=x+a n\) en \(3v+2\) cuesta a lo sumo \(F_{D+1}\).
  Se usan los vecinos \(2v,2v+1\). Tras el primer paso de T quedan
  v y \(3v+2\). La diferencia de un impar compensa exactamente el
  factor 3 entre las pendientes. El mapa de índices a los restos de
  \(2v\) sigue siendo inyectivo.

Se encadenan los cambios por la desigualdad triangular para el
número de desacuerdos. [Dos aristas](cruces/CodexBGaoPorTres.lean) ·
[Cuenta finita](cruces/CodexBGaoPotencias.lean) ·
[Límite](cruces/CodexBGaoRectas.lean).

El cruce con la [cota inferior binomial](CodexBMediaUniforme.md)
también funciona en la otra dirección. Tomando las rectas
\(n,n+1\) se obtiene en Lean
\[
              F_D\ge \binom D{\lfloor D/2\rfloor}.
\]
Así el porcentaje de fallos de GAO baja hacia cero, pero no puede
hacerlo a una tasa inferior en orden a \(1/\sqrt D\).
No se ha demostrado aquí una cota superior de ese mismo orden.

## Del árbol de padres a las V

Los 6800 padres tienen \(A=2^{16}3^2\). También cualquier
subfamilia que fija l bits y h tritos tiene paso
\(2^{16+l}3^{2+h}\). A todas les queda \(k=1\). Para un número
finito de progresiones fijadas con ese k se puede escoger una de
referencia y sumar los fallos de cada comparación. La suma de un
número fijo de proporciones que tienden a cero tiende a cero.
Las citas con la referencia ocurren a la misma fecha de ésta.
Esto permite reunir todo el grupo en casi todas las casillas,
aunque las subfamilias estén a profundidades distintas.

En este último argumento se empareja por el índice libre de las
progresiones ya escritas. Dos subfamilias provenientes de padres
distintos no tienen por qué usar el mismo t original. Fijar L
bits más del índice libre las deja a \(l+L\) bits y h tritos.
La operación tampoco obliga a que las primeras V sean iguales.
La coincidencia puede ocurrir en una V posterior.

