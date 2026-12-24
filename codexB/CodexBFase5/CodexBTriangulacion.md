# Triangular las V de cualquier conjunto de ramas

Omar Said · Propuesta de fase 5 · Desarrollo de Codex B · R287–290  
22 de diciembre de 2026 · [Idea de Omar](CodexBDeLoInfinitoALoFinito.md) · [Un viaje](CodexBLeerUnSoloViaje.md) · [Red de 45](CodexBRedFuncional.md) · [Control](control/CodexBTriangulacion.py) · [Resultados](evidencia/CodexBTriangulacion.txt)

## Las tres ramas de Omar

Cada rama es una lista ordenada de sitios de Vicuñas, los enteros
con resto 2 u 8 módulo 9. U avanza al siguiente sitio por el atajo
T con división incluida. Se continúa tras el 1, así que \(U(2)=2\).
El dibujo de una posición son las k cifras consecutivas que empiezan
en ese sitio. Se emite A = 0, C = 1, D = 2 y B o E = 3.
Se omite el tipo de salida final.

**Demostrado en Lean.** Elija cualquier cantidad de ramas cuyos sitios
iniciales sean menores que \(2^w\), incluso todas a la vez. Si
\(k\ge37w\), dibujar hasta la posición inicial k de cada rama y
conservar k cifras por posición permite **reconocer todas las
reuniones entre esas posiciones sin ningún falso positivo**.

\[
  \boxed{\quad 0\le i,j\le k\qquad
    D_k(U^i x)=D_k(U^j y)\ \Longleftrightarrow\ U^i x=U^j y.\quad}
\]

\(D_k\) denota aquí el dibujo completo. Para la lectura bastan las
posiciones 0 a \(2k-1\) de cada rama. Las dos posiciones comparadas
pueden pertenecer a la misma rama. El 37 es suficiente. No se ha
demostrado su optimalidad. [Teorema `triangula`](cruces/CodexBTreintaYSietePorBit.lean).

**Actualización R303–328.** La [distancia mínima entre los sitios
con el mismo dibujo](CodexBDistanciasDelDibujo.md) permite mejorar
la cota de 777 a [58 cifras para sitios de 21 bits](CodexBTechoDeLectura.md)
en el cuadrado. La [pareja 47 y 7](CodexBDosFalsasUves.md) delimita
qué puede fallar si se intenta leer sólo w más una constante.

## Ejemplo con dos reuniones

**Recuento exacto.** Raíz → padres 566299, 65535 y 378351 →
representante \(t=0\) de cada uno. No se extiende el ejemplo a
todos los índices del padre. La posición U cero es el sitio \(T^2r\).
Fechas T y pesos se miden desde el viajero r. El peso cuenta impares.

| Ramas | Primer sitio compartido | Índices en U | Fechas en T | Pesos |
|---|---:|---:|---:|---:|
| 566299 y 65535 | 10761680 | 52 y 15 | 75 y 18 | 50 y 16 |
| 65535 y 378351 | 71909 | 34 y 13 | 49 y 23 | 31 y 13 |
| 566299 y 378351 | 71909 | 71 y 13 | 106 y 23 | 65 y 13 |

Desde la primera V hasta la segunda faltan 19 enlaces en U en las
dos ramas ya reunidas. También se suman los vectores de T y peso,
\((57,34)+(26,18)=(83,52)\). Para las primeras dos ramas se está
registrando el primer **sitio** común desde la entrada D. Puede haber
un encuentro de T en un punto que no sea sitio.

### Los 6800 representantes de la fase 4

El [programa](control/CodexBTriangulacion.py) toma los pasos de T,
los compara con las ocho filas de U y refina la partición de sitios
por sus palabras, cifra a cifra. Se llega al 2 en todos estos ejemplos.
Eso permite incluir todos los inicios posteriores repitiendo el mismo 2.

| Longitud | Dibujos diferentes |
|---:|---:|
| 1 | 4 |
| 4 | 256 |
| 8 | 22138 |
| 16 | 145792 |
| 20 | 146314 |

Son 472085 posiciones hasta el primer 2 incluido, con 146314
sitios distintos. Veinte cifras son necesarias y suficientes para
identificarlos en **este conjunto**. A diecinueve falla al menos esta pareja.

| Padre | Posición U | Sitio | Veinte cifras |
|---:|---:|---:|:---|
| 183111 | 16 | 4228463 | `02222030022222220220` |
| 376831 | 20 | 117474671 | `02222030022222220222` |

El máximo plazo U de la muestra es 188 desde el padre 230631.
Se usan 21 bits para los sitios de entrada, con cota general 777.
La cota y el mínimo observado tienen dominios diferentes. La
primera cubre simultáneamente **todos** los sitios iniciales de
ese tamaño y todas las posiciones hasta k. Las 20 cifras se calcularon
sólo en los sitios alcanzados por los 6800 representantes, sin
limitar el número de enlaces.

## Por qué dos ramas no pueden fingir la misma V

1. Si dos sitios a y b menores que \(8\cdot2^z\) comparten una
   palabra y hay una cifra distinta de 3 en alguna posición \(i\ge z\),
   esa cifra da el tipo de su sitio. El [código con tipo final](cruces/CodexBCuatroCifrasYElExtremo.lean)
   da \(a\equiv b\bmod 9\cdot2^{L_i}\), con \(L_i\ge i\).
   Por tamaño, a y b coinciden.
2. Si a y b difieren, las \(r=k-z\) cifras finales tienen que ser
   todas 3. La [ley de la racha](cruces/CodexBLaDistanciaDeLosTres.lean)
   obliga a \(2^{\lfloor5r/2\rfloor}<4U^z a\). Por otra parte
   \(U^z a+1\le (3/2)^z(a+1)\le 8\cdot3^z\).
   Por tanto basta que
   \(32\cdot3^z\le2^{\lfloor5r/2\rfloor}\).
   [R287](cruces/CodexBDistingueDosRamas.lean) demuestra el criterio,
   que se puede usar directamente si ya se conoce la altura máxima.
3. Para las dos ramas use \(a=U^i x,\ b=U^j y,\ i,j\le k\).
   Escriba \(c(k)=\lceil485k/306\rceil\) y
   \(z=w+c(k)-k-3\). Se usa \(3^{306}\le2^{485}\),
   comprobado por el núcleo de Lean. De aquí \(3^k\le2^{c(k)}\)
   y \(a,b<8\cdot2^z\). Para \(w>0,\ k\ge37w\) se tiene
   \(0\le z\le k\) y \(5+c(z)\le\lfloor5(k-z)/2\rfloor\).
   Esto da la contradicción del apartado 2.
   [R288](cruces/CodexBTreintaYSietePorBit.lean).

## Qué significa que la capa ya esté completa

Escribamos \(V_k(x,y)\) si hay al menos un dibujo compartido en
posiciones hasta k. Se aplica siempre la condición de tamaño.

* Un contacto confirmado persiste al aumentar k.
* Si \(V_k(x,y)\) y \(V_h(y,z)\), se tiene \(V_{k+h}(x,z)\).
  El presupuesto suma las dos longitudes porque la rama y puede
  haber sido leída en dos posiciones distintas.
* \(x\sim y\) equivale a que alguna de estas capas confirme un
  contacto. Para todos los sitios menores que \(2^w\) existe una
  capa desde la que **cada** consulta responde ya la relación
  identitaria completa. La prueba toma un máximo sobre las parejas
  que realmente se reúnen, un conjunto finito.
  [R289](cruces/CodexBTriangulacionDeTodasLasRamas.lean).

Para cualquier viajero de los padres se parte de \(T^2x=(9x+5)/4\).
Si \(x<2^w\) basta \(k\ge37(w+2)\) para que los contactos den
respuestas positivas exactas. Esto se aplica a cualquier subfamilia
a b bits y h tritos, acotando sólo los viajeros incluidos en la capa.
[R290](cruces/CodexBMapasEnLosPadres.lean).

**Lo que falta.** El máximo de las fechas de reunión de todos los
pares que se reunirán existe para cada conjunto finito. La prueba
no proporciona una señal que permita reconocer ese máximo al
observar el mapa. La ausencia de contacto en una capa aislada
significa sólo que aún no se ha visto. Para probar una separación
hay que argumentar sobre todas las capas posteriores.

