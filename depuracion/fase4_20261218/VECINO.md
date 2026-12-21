# Leonas y Ratón · Menos de media casilla por millón

F4-112 a F4-114 · [Estado](ESTADO.md) · [Palabras sin 100](PATRON.md)

## F4-113 · Garantía verificada por el núcleo de Lean

Para \(r\ge0\) y \(a\) entero positivo impar, sea
\[
 m(t)=r+2^{16}a t,\qquad t=0,1,\ldots
\]
Una casilla es una clase de \(t\) módulo \(2^{373}\). La contamos
como abierta si **algún** miembro \(m>1\) carece de socio menor. Un
socio es un entero \(0<y<m\) que comparte algún destino con \(m\),
con índices libres. Se trabaja con \(T(m)=m/2\) para el par y
\((3m+1)/2\) para el impar, continuando después de 1. Se usa la
equivalencia previa de reunión con el mapa clásico.

Sea \(U(r,a)\) la cantidad de abiertas. En
[MedioMillon](lean/MedioMillon.lean) se obtiene para **cada** progresión
\[
 10^{12}U(r,a)<499629\cdot 2^{373}.
\]
Con \(a=9\) y cualquiera de los 6800 padres originales queda cubierta
más del **99,99995 %** de la población de casillas. La última línea
del teorema usa exactamente la definición `pendientePor` de
[Uniformes](../zorro20261213/cruce20261218/lean/Uniformes.lean).

El corte 389 mide las paridades conocidas. La reunión del socio
general puede ocurrir después. La nueva parte por vecino sí da una
reunión con \(m-1\) a la misma fecha a más tardar en el paso 68.
La garantía conjunta no da un plazo de llegada a 1.

## F4-112 · Por qué sirve el vecino

Denotemos por \(w_j\) la cantidad de impares en las primeras \(j\)
entradas, desde la fecha cero. Si \(w_{16}<16\) basta la criba de
[signo y peso](CEROS.md). Si \(w_{16}=16\), ponemos \(X=T^{16}m\),
\(Y=T^{16}(m-1)\). Se tiene \(3Y=X-2\). La identidad vale al primer
paso impar y se conserva mientras el origen siga siendo impar.

En pasos sucesivos se guarda una ecuación \(qY=pX+d\), con \(p,q\)
potencias de tres positivas y \(d\) con signo. Sea \(i=X\bmod2\).
Entonces \(b=Y\bmod2=(i+d)\bmod2\). Para transmitir la ecuación con
coeficientes \(p',q',d'\) se comprueban las igualdades
\[
 q'3^b p=qp'3^i,\qquad
 q'(3^b d+qb)=q(p'i+2d').
\]
Se deducen sustituyendo \(2T(X)=3^i X+i\) y \(2T(Y)=3^bY+b\).
Cuando \(p'=q'=1\) y \(d'=0\) ya hay encuentro. Una rama que pierde
la ecuación por salir de la tabla conserva el control previo por signo.

La [tabla](lean/TablaVecino.lean) tiene 90 filas de seguimiento y dos
estados especiales. El 0 olvida el vecino. El 1 registra la reunión.
En [la selección](control/elegirVecino.py) se ensayaron
\(p=3^{\max(z,0)}, q=3^{\max(-z,0)}, |z|\le5,\ |d|\le64\).
En el grupo de peso 16 y resto 2 se sumó por fila, en cada fecha, el
número de prefijos que llegan multiplicado por el de finales con
encuentro hasta 68 y con signo permitido hasta 389. Se conservaron las
90 filas con mayor suma y se volvió a contar desde cero con las demás
enviadas al 0. Se eligieron así por rendimiento. La validez sólo
depende de las identidades de cada arista usada.

| Peso en 16 | Máximo con signo por millón | Con los 90 estados por millón |
|---:|---:|---:|
| Hasta 14 | 0,196132 | 0,196132 |
| 15 | 0,404138 | 0,404138 |
| 16 | 0,787947 | 0,499629 |

Cotas redondeadas hacia arriba. En peso 16 se elimina aproximadamente
el 36,591 % del resto de F4-57. La [tabla completa](evidencia/112.csv)
incluye los dos posibles estados de resto incluso para pesos que no
aparecen en los padres. Las filas de peso inferior a 11 son entradas
auxiliares de la recurrencia. Para un mínimo mayor que 1 se tiene ya
peso al menos 11. [La segunda cuenta](control/cuentaVecino.py) evalúa
dos puntos de cada rama afín y propaga las multiplicidades hacia delante.

## Cómo se verifica

1. [EnlacePar](lean/EnlacePar.lean) y [TablaVecino](lean/TablaVecino.lean)
   acreditan la transmisión. [TramoPar](lean/TramoPar.lean) prueba la
   ecuación inicial y excluye para un mínimo una visita al estado 1.
   También arranca la criba con signo. El peso inicial de un mínimo es
   positivo, así que \(3^{w_{16}}at\) no cambia el resto módulo tres.
2. [RamasPar](lean/RamasPar.lean) prueba que cambiar \(t\) por \(t+2^n\)
   conserva todo lo leído y cambia la siguiente paridad, ya que
   \(3^{w_{16+n}}a\) es impar. Se suman las dos posibilidades sin
   suponer independencia de los vecinos y se extiende el certificado
   a toda la casilla.
3. [CifrasVuelta](lean/CifrasVuelta.lean) y [Devolver](lean/Devolver.lean)
   guardan de una vez todos los pesos. Cada uno de los cuatro enteros,
   por resto ternario y signo pendiente, contiene en la cifra \(w\)
   el número de continuaciones. La base es \(2^{374}\). Al sumar los
   dos hijos, antes de \(n+1\le373\) bifurcaciones cada cifra es a lo
   sumo \(2^{n+1}\). La prueba de división sucesiva excluye acarreos.
4. [UnirCuentas](lean/UnirCuentas.lean) resuelve los 321 bits del paso
   68 a 389. [FilasPar](lean/FilasPar.lean) introduce el vecino en los
   52 bits anteriores. El estado de encuentro vale cero incluso en la
   última fecha de seguimiento. [ExtremoPar](lean/ExtremoPar.lean)
   comprueba los dos restos por cada uno de los 17 pesos y el máximo
   entero. Se permite el signo aún indeciso en el corte.
5. [MedioMillon](lean/MedioMillon.lean) compara la cantidad de casillas
   con posible mínimo mayor que 1 y el recuento anterior. Las pruebas
   numéricas usan `decide +kernel`. [Versión y axiomas](evidencia/vecinoAxiomas.txt)
   de dos compilaciones, incluida la [familia de 34](lean/SinCien.lean).

## F4-114 · Cruce con los otros rescates

Además del vecino en los cinco padres de peso 16 se aplica la
[palabra de 34](PATRON.md) en cinco de peso 11. Son grupos disjuntos.
Sean \(S_r\) los recuentos con vecino de F4-112 y \(A_r\) la cantidad
de F4-111 en sus cinco padres, cero en el resto. Si \(U_r(b)\) es la
cantidad acreditada con \(b\) cifras ternarias de [F4-76](CIFRAS.md),
quedan en este filtro exactamente
\[
 (S_r-A_r)(3^b-U_r(b))
\]
clases de \(t\) módulo \(2^{373}3^b\). Cada pareja de residuos aparece
una vez. Para \(b=12\) el máximo sigue correspondiendo a 65535 y queda
por debajo de 0,498372 por millón. Dando igual peso a los 6800 padres
quedan menos de 0,041965 por millón. Es un [cálculo externo](control/unionVecino.py)
sobre las [trece precisiones](evidencia/114.csv). Los demás ensayos
con vecinos no se suman a esta cifra.

**Límite.** Un árbol de fracción decreciente puede dejar un mismo
entero en todos sus niveles. Sigue sin haberse retirado un padre
completo.

Para reproducir desde esta carpeta se usa
`bash control/comprobarVecino.sh palabras vecino formal`. Para `formal`
hay que incluir en `LEAN_PATH` los objetos de fase 3 y las bibliotecas
de la [compilación del laboratorio](../zorro20261213/cruce20261218/CIERRE.md).
Se crean objetos nuevos en una carpeta temporal.
