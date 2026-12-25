# Avocetas · Las respuestas que se repiten al trasladar el origen

24 de diciembre de 2026 · Codex B · [Relojes en cada padre](CodexBAvocetasRelojesEnCadaPadre.md)
· [Primera frontera](CodexBAvocetasFronteraFinita.md) ·
[Siete puntos](CodexBAvocetasSieteReglas.md).

## Dos planos, dos preguntas

Usamos \(T(n)=n/2\) en pares y \(T(n)=(3n+1)/2\) en impares,
continuando tras 1. El reloj parte de cero. Sea \(w_j(x)\) el número
de entradas impares antes de \(j\). En \(D\ge16,\ U=2+b\ge2\),
la celda con origen \(x\) representa \(x+2^D3^U t,\ t\ge0\).

* `Todos` pide para cada miembro \(n\) algún \(0<y<n\)
  con \(T^ky=T^dn,\ d\le D\). El reloj rival \(k\) es libre.
* `Unica` pide que baste una fórmula afín del socio en
  \(t\) con relojes fijos.

La segunda condición implica la primera. [Tres reglas necesarias](CodexBAvocetasTresReglasNecesarias.md)
las separa dentro de cada padre. Al hablar de estabilidad comparamos
cada respuesta consigo misma. Para hablar de frontera común se
necesita además probar la coincidencia de ambas.

## Un criterio de repetición

1. [R2123](cruces/CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones.lean) parte de un impar \(x\) y **cualquier**
   paso positivo \(M\). Algún \(x+Ms\), con \(s>0\), admite una
   identidad afín a fecha propia uno en cierta precisión \(U\),
   que se puede pedir tan alta como se quiera. Se separa la potencia
   de tres de \(M\) y se ajusta el resto por coprimalidad. Se aplica
   la [construcción con cinco tritos](CodexBAvocetasRelojesEnCadaPadre.md).
2. Si un plano completo de una de las dos preguntas se repite desde
   \(x\) en **todos** los \(x+Ms\), su primera fila \(D=16\) debe
   tener alguna celda afirmativa. En efecto, por el punto anterior
   una traslación llega a una y la repetición la devuelve al inicio.
   [R2124](cruces/CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero.lean) incluye el caso de frontera común.
3. Sobre un rectángulo \(D\le F,\ U\le V\), cada respuesta es
   monótona en el número de traslaciones de paso \(2^F3^V\).
   Una respuesta afirmativa se restringe a cada cola. Para cada
   celda y cada pregunta hay a lo sumo un cambio. El máximo de
   sus instantes, si los hay, deja constante la caja entera
   ([R2125](cruces/CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado.lean)). Se prueba existencia. No se
   supone un procedimiento para averiguar el último cambio.
4. Si hay una regla en \((16,V)\) y otra en \((F,2)\), el resto del
   plano queda afirmativo por inclusión de precisiones. Alguna cola
   aritmética conserva los dos planos completos por separado
   ([R2129](cruces/CodexBAvocetasDosExtremosFijanLosDosPlanos.lean)). Para repetir desde un origen concreto
   basta además tener certificadas todas las celdas negativas de la
   caja por fallos arbitrariamente altos. Cada cola retiene un fallo.

## Infinitos planos en un padre

Para **cada** padre \(r\) y cada \(U\ge2\), escoger una clase a esa
precisión con fallos arbitrariamente altos a fecha 16. Existe porque
la [reserva en el padre](CodexBAvocetasRelojesEnCadaPadre.md) es mayor
que \(3/5\) y las clases son finitas. Dentro de ella hay una regla a
fecha uno con
\[
                     V=U+\lceil(8(U+1)+52)/5\rceil.
\]
Con esa regla guardada, mover el origen por \(2^{16}3^V q\) para
hacer \(T^{16}x\) divisible por 1024. Su incremento es impar. Bastan
diez bits. Se tienen
\[
 2^{16}(T^{16}x+1)\le3^{16}(x+1)<2^{26}x\quad(x\ge2).
\]
Por tanto \(T^{26}x<x\). Se conserva en la progresión de paso
\(2^{26}3^2\) ([R2126](cruces/CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis.lean)).
Aplicar ahora la estabilización en la caja \((26,V)\).

En cada plano obtenido, la primera fila falla en \(U\) y se cumple
en \(V\). Las dos respuestas se repiten en el paso \(2^{26}3^V\).
Tomar el \(V\) obtenido como nuevo \(U\) distingue el plano siguiente
de todos los anteriores. [R2130](cruces/CodexBAvocetasMapasEstablesQuePidenMasTritos.lean) y
[R2131](cruces/CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre.lean) formalizan la conclusión bajo la
hipótesis de fallos arbitrariamente altos. El cálculo de la reserva
en los 6800 es externo. En particular ni siquiera restringir los
orígenes a un descenso a más tardar en 26 da un catálogo finito
de estos planos completos.


## Cuándo se puede empezar en el superviviente original

Considerar los [6800 orígenes de F4-362](CodexBAvocetasFronteraFinita.md).
Para todos ellos se pueden repetir las respuestas **comunes** de
ambos planos en cualquier franja \(0\le b\le B\). El paso
\(2^{688}3^{2+B}\) basta. Para el plano entero sin recortar la
altura ternaria, exactamente **868** permiten repetir desde el
mismo \(x\) con un paso fijo. Los otros **5932** obligan a cambiar
la primera fila en alguna traslación de cada progresión de paso
positivo.

La parte relativa a \(b\le187\) usa los cortes locales de la
[primera frontera](CodexBAvocetasFronteraFinita.md). Para el plano
sin cota se importa el mismo dato de [Oliveira e Silva, tabla 4](https://doi.org/10.1090/S0025-5718-99-01031-5),
en [pasos del atajo](https://sweet.ua.pt/tos/3x_plus_1.html).
Para \(1<y<x\) el primer descenso se da a más tardar en 722.
El máximo \(x\) del lote es 523802166856383. La conclusión que
usa ese récord es condicional a la tabla externa.

| Primera fecha propia \(H\) con visita de un menor | Casos | ¿Se repite el plano entero desde \(x\)? |
|---|---:|---|
| 0 | 284 | Sí |
| 1 a 16 | 584 | Sí |
| más de 16 | 5932 | No |

* Para \(H\le16\) las reglas afirmativas alcanzan los dos extremos.
  Las negativas se certifican por fallos arbitrariamente altos en
  los cortes interiores del rectángulo. Aplicar R2124, por ejemplo
  con \(F=688,\ V=189\).
* Si \(H>16\), ningún \(U\) arregla la primera fila en el propio \(x\).
  R2123 asegura el cambio. Para repetir cada franja *acotada* también
  hay que encontrar fallos arbitrariamente altos cuando \(b>187\).
  El propio \(x\) como único testigo no bastaría.

### De un fallo a fallos arbitrariamente altos

El [cálculo de alturas](combinado/alturas.py) y su
[contraste](combinado/contraste_alturas.py) verifican que la primera
esquina física es también una victoria de precio. En las 6516 filas
con \(H>0\), tomar \(J=H-1,\ W=w_J(x),\ Z=T^J x\). A esa fecha
el recorte anterior excluye todo visitante menor, sujeto al récord.
Si hubiera una victoria de precio estricta en algún reloj \(k\),
la fórmula afín obligaría al visitante a estar en
\[
                x\le y\le\left\lfloor(2^J Z-1)/3^W\right\rfloor .
\]
Un empate exigiría ya un menor. Se controlaron 24351 sitios en esos
intervalos, de ellos 23919 en las 5932 filas tardías. Ningún intervalo
contiene más de trece sitios. Todos bajan de \(x\) en a lo sumo
688 pasos. Si \(k>721\), quitar el prefijo hasta esa bajada deja
un visitante menor. Si \(k\le721\), se aplica la comparación sobre
el borde de 721. [R2132](cruces/CodexBAvocetasTreceVecinosParaDescartarElPrecio.lean) formaliza este paso.

Así \(H\) es también la primera victoria de precio, ya que cualquier
victoria anterior se prolongaría a \(J\).
[F4-361](../../depuracion/fase4_20261218/PRIMER_PRECIO.md) implica
que, a fecha \(J\), la densidad de ausencia en
\(x+2^J3^U\mathbb N\) tiende a uno al aumentar \(U\).
Dentro de cualquier precisión dada hay por tanto una más fina con
fallos arbitrariamente altos. Eso cubre los cortes de la primera
esquina con cualquier \(b\). Las demás esquinas usan los fallos
cofinales locales ya certificados. A partir de \(D=688\) todo
es afirmativo por las reglas de cada última esquina.

## Cuántos orígenes permiten repetir ambos planos por separado

**Deducción escrita, para cada padre.** Entre todos los orígenes
\(x=r+589824t\), la densidad natural de los que admiten un paso
común para repetir cada uno de sus dos planos completos es exactamente
la densidad de \(H(x)\le16\). Está estrictamente entre cero y \(2/5\).
Aquí se permite que las dos respuestas sean diferentes entre sí.

La necesidad se obtiene de R2123. Para la suficiencia en densidad
fijar \(F\ge16,V\ge2\). Si se tienen las dos reglas de los extremos,
en cada clase módulo \(2^F3^V\) las dos respuestas sobre el rectángulo
ya se estabilizaron salvo un prefijo finito. Así, a estos \(F,V\)
fijos hay sólo finitas excepciones entre los orígenes con ambos
extremos. Las pérdidas al exigir \(F\) se acotan por la densidad sin
descenso hasta \(F\), que tiende a cero por Terras, también dentro
del padre de densidad positiva. Para \(V\) se usa R2128. Por encima
del borde, una visita al destino antes de \(16+K(V)\) proporciona
la primera regla. La [aproximación por relojes](CodexBAvocetasRelojesEnCadaPadre.md)
hace tender a cero la densidad de visitas perdidas al aumentar \(V\).
Se fijan primero ambos límites para un error dado y después se toma
la densidad. La cota superior sale de la reserva de \(3/5\) y la
positividad de la progresión de R2123.

## Contraste con diez bits nuevos

[El cálculo de diferencias](combinado/diferencias.py) partió de
los 6800 orígenes anteriores y los ocho ensayos con otros centros.
Al tomar todos los candidatos y ordenar por \(k-d\) recuperó las
7684 reglas de la primera frontera y las 31 de los ensayos. Conservar
sólo las esquinas de \((d,k)\) antes de pasar a la diferencia pierde
información en 56 de 6808 casos.

En cada padre se ajustaron después diez bits conservando los 1024
tritos de la [regla con retraso](CodexBAvocetasRelojesEnCadaPadre.md).
Se obtuvo descenso tras 16 y a más tardar en 26. Para esos nuevos
orígenes se calculó la frontera de **una fórmula afín**. Hubo 6792
listas de dos y ocho de tres. La primera fila necesita entre 561 y
708 tritos adicionales del índice, con 83 valores distintos.
El [control](combinado/contraste_diferencias.py) verificó las
pendientes y 6808 ausencias de visitante hasta el corte de R2128.
En efecto, entre dos esquinas \((D,b),(E,c)\), con \(D<E,\ b>c\),
basta excluir la regla en \((E-1,b-1)\). Se usa el destino a
\(E-1\) y se permite al socio \(E-1+K(b+1)\). Aquí
\(K(u)=\lfloor\log_2(3^u)\rfloor\). Este último contraste no
clasifica la libertad de cambiar de socio en cada índice.
