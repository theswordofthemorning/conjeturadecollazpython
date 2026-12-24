# Avocetas · Dos bordes, copias y nacimientos

[Volver al resultado principal](CodexBAvocetas.md) · R675–695 y R700–717.
Se usan \(V_i=8+18i,\ N_p=V_i+18\cdot2^d p,\ 0\le i<2^d\),
el atajo \(T\) y los dos prefijos \(2\cdot3^k,3\cdot3^k\), \(k\ge0\).
No se pide el emparejamiento de cuatro números en esta nota.

| Prueba | Relojes de los dos prefijos |
|---|---|
| `Exacta` | \(d+5,d+4\), en ese orden |
| `Ventana` | ambos de \(d+1\) a \(d+5\) |
| `Libre` | ambos de 0 a \(d+5\) |

Una excepción adicional aquí es `Ventana` sin `Exacta`.

## Las dos explicaciones de la ventana final

En la fecha \(d+1\) escribamos \(z=T^{d+1}V_i,\ w=w_{d+1}(V_i)\).
Las entradas de la pareja son \(z+2v,z+3v\), con \(v=3^{w+2+k}\).
Para \(0<z<v,\ v=3^a,\ a\ge2\), [R675](cruces/CodexBAvocetasDosRazones.lean)–[R677](cruces/CodexBAvocetasVentanaDeCuatro.lean) dan

\[
 \operatorname{Cita}_4(z+2v,z+3v)
 \quad\Longleftrightarrow\quad a\text{ par y }(z=1\ \lor\ z=v-1).
\]

Se prolonga una cita hasta un extremo del plazo. Al acotar la parte
constante de cada palabra y comparar las pendientes, quedan dos
posibilidades que se verifican con los residuos binarios.

A la derecha del tablero se mide \(j=2^d-1-i,\ W_j=10+18j\).
Sea \(U(x)=x/2\) si es par y \((3x-1)/2\) si es impar.
Como \(V_i+W_j=9\cdot2^{d+1}\), en los primeros \(d+1\) pasos las
dos órbitas, con \(T\) y \(U\) respectivamente, tienen la misma
paridad en cada entrada. [R678](cruces/CodexBAvocetasReflejo.lean)–[R680](cruces/CodexBAvocetasDosBordes.lean) prueban

\[
 z+U^{d+1}W_j=9\cdot3^w .
\]

Esto implica \(0<z<v\). El primer extremo \(z=1\) es la
[señal de visita](CodexBAvocetasCiclos.md). El segundo exige exactamente
\(k=0,\ U^{d+1}W_j=1,\ w\) par. Son excluyentes.

## Toda adicional vuelve, pero estas dos copias no las generan todas

Si se fija \(j\) y se traslada \(i\) a \(i+2^{d+t}-2^d\), la adicional
vuelve para \(t\) par. Para \(t\) impar falla toda la ventana, incluso
cambiando \(k\). En efecto \(U(1)=1\) y cada paso invierte la paridad
del peso. Un ejemplo es \(d=5+2n,\ i=2^d-4\) ([R681](cruces/CodexBAvocetasTodasLasExcepciones.lean)).
La otra copia viene de seis divisiones por 2 y cambia
\((d,j)\) en \((d+6,64j+35)\), con \(i'=64i+28\) ([R682](cruces/CodexBAvocetasReducirExcepciones.lean)).

`Nueva` significa que no se puede quitar ninguna de esas dos copias.
[R683](cruces/CodexBAvocetasSiempreNuevas.lean) construye un caso para cada \(d=18+18n\) con
\(j=(2^{d-1}-14)/27\). Hay muchos más. Llamemos \(A_d\) al número
de adicionales nuevas, y \(S_d\) al de sufijos con alguna `Ventana`,
uniendo todos los \(k\). Por [R691](cruces/CodexBAvocetasCuantasNacen.lean)–[R693](cruces/CodexBAvocetasDosExponenciales.lean), para \(h,d\ge0\)

\[
 A_{h+36}\ge \frac{1784}{5000}(33/25)^h,\qquad
 A_d\le S_d,\qquad \frac{S_d}{2^d}\le8(17/25)^d .
\]

Para la primera cota, cada unidad ternaria \(y\) con \(U^h y=2\)
se envía de forma inyectiva a una nueva. Se elige \(y\) o \(2y\)
para ajustar el peso y se antepone un tramo de 35 pasos con dos impares.
Hay 54 certificados de residuos módulo 81 con levantamiento explícito
([R684](cruces/CodexBAvocetasLevantarElReflejo.lean)–[R686](cruces/CodexBAvocetasAjusteDeParidad.lean)). Las cotas de los árboles inversos de ambos signos
se obtienen con pesos enteros por clase módulo 81. La comparación
de la suma de pesos de los hijos con el peso del padre usa los
factores \(33/25\) y \(34/25\), comprobados sobre residuos módulo 243
([R687](cruces/CodexBAvocetasDosArboles.lean)–[R690](cruces/CodexBAvocetasConteoDeUnidades.lean)). [R694](cruces/CodexBAvocetasCuadrados.lean) y [R695](cruces/CodexBAvocetasHuecoExponencial.lean) deducen que para \(d\ge54\) existe un bloque
diádico positivo de longitud \(2^{\lfloor d/2\rfloor}\) sin `Ventana`
para ningún \(k\).

## Qué cambia al dejar libres los relojes

Si existe alguna `Libre` existe una con \(k<d+7\) ([R706](cruces/CodexBAvocetasLibreEnEscalaFinita.lean)).
Esto decide la unión sobre \(k\). En una visita local pueden funcionar
infinitas escalas. Sea \(F_d\) la cantidad de sufijos con alguna `Libre`.
Por [R710](cruces/CodexBAvocetasRelojesCompletos.lean)–[R712](cruces/CodexBAvocetasNingunaParejaEscalada.lean)

\[
 \frac{F_d}{2^d}\le2048(d+8)(31/32)^d .
\]

Desde \(d=704\) hay un bloque diádico positivo sin acierto alguno de
longitud \(2^{\lfloor d/64\rfloor}\). Desde \(1504\) sirve
\(2^{\lfloor d/32\rfloor}\).

La parte que se añade a la ventana se cuenta al prolongar una cita
hasta \(d+5\), con la otra fecha \(j\le d\). Para \(n=d+5-j\),
\(Y=T^j V_i,\ u=w_j(V_i)+k,\ Q=2^{n-4}9\cdot3^u\), queda

\[
 T^n(Y+Qp)=Y+Qq,\qquad (p,q)\in\{(2,3),(3,2)\}.
\]

Si \(a=w_n(Y+Qp)\), se necesita \(2^n\le3\cdot3^a\).
Ponderando cada palabra por \(26^a15^{n-a}\), la suma sobre un
período binario es \(41^n\). Sólo pueden servir a lo sumo
\(2(31/16)^n\) residuos ([R700](cruces/CodexBAvocetasPesoDeUnaPalabra.lean) y [R701](cruces/CodexBAvocetasPalabrasCargadas.lean)). [R702](cruces/CodexBAvocetasDesfase.lean)–[R705](cruces/CodexBAvocetasReducirLaFechaTemprana.lean) acotan \(u<d+7\)
y dan unicidad de \(Y\) por orientación, escala y residuo.
La cota de antecedentes de [R690](cruces/CodexBAvocetasConteoDeUnidades.lean) permite sumar sobre las fechas con
factor \(4(22/16)^j\) por candidato ([R707](cruces/CodexBAvocetasCuantasColumnasPorEntrada.lean)–[R709](cruces/CodexBAvocetasTodasLasTempranas.lean)).

### También hay bloques completos de citas adelantadas

Para cualquier \(L\), en todo \(d\) suficientemente alto hay un bloque
de \(L+1\) sufijos con \(T^{d+5} N_2=T^{d-4}N_3\) y otro con
\(T^{d+5} N_3=T^{d-5}N_2\). En los dos falla `Ventana` para todo \(k\).
[R713](cruces/CodexBAvocetasInstalarUnDestino.lean)–[R717](cruces/CodexBAvocetasNueveYDiez.lean) parten de \(d=8,i=91\) y \(d=11,i=966\), con \(Y=2780,2447\)
y pesos 3 y 2 respectivamente. Dos incrementos de peso de 30 y 116
conservan las congruencias necesarias para levantar esos ejemplos.
La [decisión para cada desfase fijo](CodexBAvocetasDesfases.md)
determina exactamente cuándo existe ese tipo de bloque.
