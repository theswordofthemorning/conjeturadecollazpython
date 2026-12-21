# Codex B · Límite del cierre por dos auxiliares en cinco padres

20 de diciembre de 2026 · HP · [Definición de Astra, F4-256](../../depuracion/fase4_20261218/FIN_DE_RACHA.md) · [Bandas, F4-261](../../depuracion/fase4_20261218/CEROS_AISLADOS.md)

**Prueba escrita y recuento exacto externo.** Para cada uno de estos
cinco padres hay **más de 100 casillas por mil millones** que resisten
todo árbol finito de bits con cierre D o (L y R) en las hojas, incluso
con los 14 tritos de t y con cualquier reloj del visitante. Esto impide
alcanzar el 99,99999 % por ese método para casillas enteras en la
resolución indicada. Otros criterios de retirada y el problema de
Collatz quedan abiertos. Padres retirados por esta prueba, cero.

Raíz → padre \(x=P_r(t)=r+589824t\) con \(r=2^{16}a-1\) →
subfamilia con 373 bits y 14 tritos de t. El paso de x es
\(2^{389}3^{16}\). Hay \(2^{373}3^{14}\) casillas en cada uno de los
cinco padres. Los resultados [redondeados hacia fuera](CodexBCotas.txt)
se expresan por mil millones sobre el total del padre. La última
columna es una cota inferior, no una estimación de la frecuencia.

| Padre | Columnas ternarias admitidas de 4782969 | Coste máximo por desplazamiento no nulo en el tramo corto | Casillas resistentes, mínimo |
|---:|---:|---:|---:|
| 65535 | 3838686 | 2,811995099140 | 107,995881069126 |
| 262143 | 4481581 | 4,579965477316 | 124,785779073306 |
| 327679 | 4278646 | 3,659336579390 | 119,848466907492 |
| 458751 | 4437296 | 2,869022291912 | 125,218387225287 |
| 524287 | 3773092 | 7,349226826721 | 101,565206681900 |

Las [fracciones completas](CodexBRacionales.txt) usan la unidad como
masa del padre. Con menos de 14 tritos se proyecta la obstrucción,
porque el cierre a menor precisión implica el mismo cierre a mayor
precisión. Cada casilla proyectada representa el mismo número de
casillas finas. La prueba de este texto se limita a \(u\le16\).

## 1. Qué se cuenta

Se itera \(T\) tras 1. El paso par divide entre dos y el impar toma
\((3x+1)/2\). Usaremos
\[
 w_i(z)=\sum_{\ell<i}(T^\ell z\bmod 2),\quad
 R_i(z)=2^i/3^{w_i(z)},\quad
 E_i(z)=\sum_{\ell<i,\ T^\ell z\ {\rm par}}R_\ell(z).
\]
Se tiene
\[
 R_i(z)(T^iz+1)=z+1+E_i(z),\qquad
 R_j(z)\le R_i(z)+E_j(z)-E_i(z)\quad(j\ge i).
\]
Basta mirar un paso. En par se duplica R y se añade su valor
anterior a E. En impar se multiplica R por \(2/3\) y E queda igual.

Poner \(J=389,\ Z=T^Jx,\ W=w_J(x),\ C=5/8\). Se toma sólo
\[
                 W\ge248,\qquad E_J(x)\le C .
\]
Los primeros 16 bits de paridad de x son unos. Por ello \(E_{16}=0\)
y \(R_{16}=2^{16}/3^{16}\). Se deduce \(R_i(x)<1\) en todos los
sitios \(1\le i\le J\). Usamos
\(P(j)=\min\{w:3^w>2^j\}\). En particular \(P(389)=246\).

En cualquier columna ternaria las 373 paridades a partir de 16
recorren todas las palabras una vez. En efecto, al variar el siguiente
bit de t tras fijar \(j-16\) bits, el incremento de \(T^j x\) es un
múltiplo impar de \(3^{w_j(x)}\). El mismo argumento vale para un
arranque con cualquier coeficiente impar. Se usará también en y.

Para dejar las bandas libres se ha de excluir, simultáneamente para
todo \(h\ge0\) y \(1\le M\le2^h\), el [pase de F4-256](../../depuracion/fase4_20261218/lean/PrecioLibre.lean)
\[
  T^d y=V=3^h(Z+1)-M,\quad y\ge0,\quad p=w_d(y),\quad
  e=p-W-h\le16,\quad \lambda=2^{d-J}/3^e\le1,
  \qquad \lambda=1\Rightarrow y<x .
\]
La condición de bandas libres es S. Es invariante en la casilla
por el transporte del pase y del destino. En particular podemos
escoger representantes grandes al calcular.

## 2. Visitante de reloj mínimo

Fijados h y M con pase, escoger el menor d. Es positivo, pues
\(3^W>2^J\). En todo prefijo no vacío
\[
                    R_i(y)\le\lambda \qquad (1\le i\le d).
\]
Si no, al retirar el prefijo quedaría precio estrictamente menor que
uno, sin aumentar el peso. El primer bit es impar. Así
\(2/3\le\lambda\le1\), y para un e dado sólo cabe
\(d=J+\lfloor e\log_2 3\rfloor\) si el precio llega a \(2/3\).
El programa usa comparaciones de enteros.

**Aviso de signo.** Tras i pasos, con \(1\le i<d\), si
\(\lambda 3^{w_i(y)-1}<2^i\), el primer sitio con resto 1 módulo 3
desde i, si llega antes de d, debe ser impar. En efecto, desde
\(z=T^i y\) seguir en paralelo \(\lfloor z/3\rfloor\). Mientras el
resto es 2 comparten las paridades y la relación. Si en el primer
resto 1 el bit es par, el auxiliar alcanza el mismo valor un paso
después, con un impar más. Sustituir el prefijo por este arranque
da peso \(p-w_i(y)+1\le p\), reloj \(d-i\) y precio
\(\lambda 3^{w_i(y)-1}/2^i<1\). Contradicción.
Desde el primer impar el resto de la ruta es siempre 1 o 2. Un impar
lo lleva a 2 y un par lo intercambia. El aviso se conserva en 2 y
se consume en 1. [Demostrado en Lean](CodexBMinimo.lean).

Escribir \(\Delta=2^{16}/3^{17}\) y
\[
 A=E_J(x)-R_J(x)(M-1)/3^h,\qquad
 y+1+E_d(y)=\lambda(x+1+A).
\]
Como \(3(M-1)\le3^h\), para \(i\le J\)
\[
        E_i(x)-R_i(x)/3\le A\le C,\qquad -\Delta\le A .
\]
Además cada par de y aporta a lo sumo \(\lambda/2\) a E por el
piso aplicado tras el paso. Por F4-257,
\(d+W+h\le J+p+9\), luego \(d-p\le150\) y
\(E_d(y)\le75\lambda\).
[Identidad, franja y ventana en Lean](CodexBEnergia.lean).
Allí la letra A del programa Lean es el numerador entero de E.

## 3. Tramo corto de desplazamientos de reloj, de e igual a −10 hasta 16

Sea \(k=d-373\), entre 0 y 41. Poner
\[
 f=\{\lambda(x+1)\},\qquad s=\lfloor\lambda(x+1)\rfloor-1-y .
\]
Se tiene \(s+f=E_d(y)-\lambda A\), luego \(-1\le s\le75\).
Si \(s=-1\) hace falta \(1-f\le\lambda C\). En empate de precio,
equivalente a \(e=0\), se exige \(s\ge1\).

Por \(\lambda(x+1)=2^k(a+9t)/3^e\), para cada s la fracción f y
los k primeros bits de y quedan fijados por
\(q=t\bmod 3^{\max(e-2,0)}\). Se prueban las paridades de esos k
pasos con el piso y el aviso. El aviso sólo se activa tras al menos
un paso. Luego se alinean \(X=T^{16}x,\ Y=T^k y\) y se define
\[
 g=16+e-w_k(y),\quad
 D=3^{(-g)_+}(X+1)-3^{g_+}(Y+1),\quad
 U_D=\frac{2^{16}D}{3^{16+(-g)_+}} .
\]
El incremento de t en un periodo de q aumenta y en un múltiplo
de \(2^k\). Por la fórmula de E, \(U_D=x+1-(y+1+E_k(y))/\lambda\).
Queda fijo para ese q y s. Los estados cumplen \(-9\le g\le6\)
por \(w_k\le k\) y el piso, con \(g=6\) sólo si \(k=0\).

Para los 373 pasos pendientes de Y se empieza en fecha efectiva 16,
peso efectivo \(16-g\), y se incrementa el peso con cada impar.
Escribimos G para la suma de \(2^j/3^w\) en los pares de este tramo,
usando fecha y peso efectivos. Entonces
\[
 G=(E_d(y)-E_k(y))/\lambda=U_D+A,\quad
 0\le G\le75,\quad U_D-\Delta\le G\le U_D+C.
\]
El peso final es \(W+h\ge248\). En la fecha efectiva j se exige
\(w\ge P(j)\) y se activa el aviso en igualdad. Para \(k=0\) se
empieza en peso 10 con el aviso apagado y se exige el piso sólo
tras el primer paso, necesariamente impar. En los demás casos
podemos olvidar el aviso heredado al entrar en 16, lo que sólo
admite más recorridos. El resto de Y se calcula como
\((-1-D/3^{g_+})\bmod3\), pues \(X+1=3^{16}(a+9t)\).
Cuando \(k=0\) el resto inicial es irrelevante por el primer impar.

En una columna de 14 tritos, variar t en \(3^{14}\) aumenta Y en
\(3^{32-g}\). Es impar. Cada palabra pendiente de Y corresponde a
una sola casilla binaria, también al condicionar por un prefijo
binario compatible de x. En particular se pueden restar recuentos
de palabras de Y sin suponer independencia de las dos rutas.

### 3.1. Columnas y desplazamientos no nulos

[CodexBColumnas.cpp](CodexBColumnas.cpp) usa como representante de
cada q el parámetro q más su periodo. Si \(D=0,\ g\le0\) se descarta
la columna entera. Para \(D\ne0\) se toma la unión exacta de las
columnas aún admitidas que producen cada par \((g,D)\). Invertir los
14 tritos convierte un prefijo de cifras bajas en un intervalo.
Se descartan los estados con \(U_D<-C\) o \(U_D>75+\Delta\).

Para cada estado se cuentan las palabras de Y con piso, aviso, peso
final al menos 248 y franja de G. Cada par aporta
\(\lfloor1024\cdot2^j/3^w\rfloor\) al contador. El total debe caer en
\[
 [\max(0,\lceil1024(U_D-\Delta)\rceil-150),\
        \lfloor1024(U_D+C)\rfloor].
\]
Los 150 cubren todos los errores de redondeo. La tabla acumulada
distingue hasta 16384 y agrupa el desborde en una sola casilla,
que se cuenta entera si la franja la toca. Se multiplica el número
de palabras por el de columnas de ese estado y se suma, permitiendo
solapamientos entre estados. Dividir entre \(2^{373}3^{14}\) da
el coste corto de la tabla.

### 3.2. Desplazamiento cero y g positivo

Se protegen todas las columnas frente a los seis posibles
\(Y+1=(X+1)/3^g,\ 1\le g\le6\), incluso si el estado no llegó a
presentarse en alguna columna. Se recorren 26 bits de x, hasta
fecha 42. En cada paso se mantiene la diferencia D de la sección 3,
ahora con los valores actuales y \(g=w_x-w_y\) efectivo. El bit de Y
es el bit de X más D módulo dos. Con \(A_x=3^{w_x}E\) y
\(A_y=3^{w_y}G\) el nuevo D en fecha j es
\[
               D=(3^{(-g)_+}A_x-3^{g_+}A_y)/2^j.
\]
Esto se obtiene restando las dos identidades de energía, ya que el
desplazamiento de partida era cero. Las cuentas de esos 26 pasos
son exactas. Los rivales con el mismo peso y numerador se fusionan,
pues tienen también el mismo Y y los mismos futuros posibles. Se
olvida el aviso en todo este recuento.

Se descarta el rival si rompe el piso tras un paso o \(G>C\).
Se abandona un prefijo de x si rompe el piso, si \(E>C\) o si
en algún paso un rival activo tiene \(g\le0,\ 0\le D<2^{-g}\).
Esta última poda sólo elige el subconjunto que se va a proteger.
Para cada prefijo restante se toma
\[
         \max(0,\ N_x^{\rm inf}-\sum N_y^{\rm sup}).
\]
Los números cuentan sufijos hasta J con piso, peso final mínimo 248
y energía a lo sumo C. En unidades de \(1/32768\), la energía previa
se redondea de una vez hacia arriba en x y hacia abajo en Y. Se
aplica el mismo sentido a cada aporte futuro por separado. El número
de sufijos para presupuesto b es la suma del sucesor impar con b y
del par con b menos su aporte, sin incluir pesos insuficientes ni
presupuestos negativos. La resta usa la biyección de palabras por
prefijo. La parte positiva es válida porque en cada prefijo se
garantizan al menos cero.

[CodexBConteos.cpp](CodexBConteos.cpp) da
[19549235 prefijos con saldo positivo](CodexBBase.txt).
La suma dividida por \(2^{373}\) garantiza por columna al menos
**182,878832171396** por mil millones antes de los otros descuentos.
Sólo se retienen prefijos con saldo positivo para el siguiente tramo.

## 4. Desplazamientos largos hacia atrás

Sean \(e=-r,\ r\ge11,\ m=\lceil r\log_2 3\rceil,\ d=J-m>0\).
Aquí r es el desplazamiento de peso, distinto del índice del padre.
Se exige \(3^r/2^m=\lambda\ge2/3\). La primera paridad de y es impar.
En fecha efectiva \(m+j\) el peso efectivo es \(r+w_j(y)\). Desde
\(j=1\) rigen el mismo piso y aviso, con resto inicial 2. Se cuentan
las palabras de longitud d que acaban en 248 y las que acaban por
encima, por separado. Su peso efectivo final es \(W+h\).
[Los 137 relojes y sus recuentos](CodexBLargas.txt) incluyen los
relojes con coste nulo.

Fijar la columna ternaria y un prefijo de x hasta
\(i=m-\ell,\ 16\le i\le m\). Quedan \(2^{d+\ell}\) elecciones de x
separadas por \(2^i3^{16}\). Módulo \(2^d\), los valores
\(\lambda(x+1)\) recorren una malla completa de paso \(2^{-\ell}\),
pues el multiplicador \(3^{r+16}\) es impar. Para una palabra de y
de longitud d se conocen \(y\bmod 2^d\) y \(E_d(y)\). Por la
identidad de la sección 2, sólo cabe un intervalo de longitud
\(\lambda(C-E_i(x)+R_i(x)/3)\) en esa malla circular. La proporción
para esa palabra queda acotada por
\[
  2^{-d}\big[2^{-\ell}+\lambda(C-E_i+R_i/3)\big].
\]

**Caso 248.** Aquí \(W=248\) y \(h=0\) forzosamente. Por ello
\(A=E_J(x)\ge E_i(x)+L_i\) con
\(L_i=\max(0,2^J/3^{248}-R_i(x))\). El corchete admite el
mayorante más pequeño
\[
            2^{-\ell}+\lambda(C-E_i)(1-L_i/C),
\]
ya que \(0\le L_i<C\) y
\(\max(0,C-E_i-L_i)\le(C-E_i)(1-L_i/C)\).
Separar este caso importa para el margen del padre 524287.

Para promediar los corchetes se cuentan prefijos por fecha y peso,
con la suma de sus energías redondeadas abajo. Se divide por
\(2^{i-16}\), incluidas en el denominador las palabras descartadas.
Hasta 42 se usan los antecesores de los prefijos con saldo positivo,
cada uno una vez. Desde 42 se expande por los dos bits, aplicando
el piso y el límite C a la energía redondeada hacia abajo. Esto
puede añadir prefijos y sólo aumenta los mayorantes. Se escoge el
menor promedio entre \(0\le\ell\le\min(15,m-16)\) por reloj y por
tipo de terminación. No se mezcla la elección de malla dentro de un
mismo recuento. Multiplicando por el respectivo número de palabras
de y y \(2^{-d}\), y sumando los relojes, se obtiene como máximo
**44,813192869654** por mil millones por columna.

## 5. Saldo e implicación

[CodexBSaldo.py](CodexBSaldo.py) usa aritmética racional. Si f es
la fracción de columnas admitidas, el saldo inferior final es
\[
       f\,(\text{base}-\text{coste largo})-\text{coste corto}.
\]
Incluye sólo casillas con S. El destino es unidad módulo tres tras
el primer impar, y \(3^W>2^J\). Por
[BandasLibres.unos y no_cierre](../../depuracion/fase4_20261218/lean/BandasLibres.lean)
la continuación de unos mantiene S e impide D y R. Para un árbol
finito se realiza esa prolongación por encima de su profundidad
máxima, en la misma casilla. Cualquier cierre anterior persistiría
por [FinDeRacha.persiste](../../depuracion/fase4_20261218/lean/FinDeRacha.lean).
Por tanto no se cierran todas las hojas. El entero elegido puede
cambiar al crecer la profundidad. Esto tampoco pone una cota al
porcentaje si se permite contabilizar sólo trozos de una casilla
de los 373 bits en lugar de exigir su cierre entero.

## 6. Verificación y uso

* La parte **demostrada en Lean** comprende la elección del reloj,
  el piso, el aviso y las desigualdades de la sección 2 en los dos
  módulos enlazados. [Fuentes y axiomas](CodexBLean.txt). La cuenta
  de casillas y su combinación son **externas**.
* El recuento guarda cada coeficiente en seis palabras de 64 bits.
  Ninguno supera \(2^{373}\). No hay acarreo hacia otro coeficiente.
  Los numeradores de prefijos hasta 42 caben en 128 bits, pues la
  energía retenida no supera \(5/8\), los pesos son a lo sumo 42 y
  al alinear se llega a lo sumo al mayor de ambos pesos.
* [Control independiente](CodexBControl.py) hasta fecha 28, con
  corte 23, peso final mínimo 19 y escalas 64 y 16. Recorre enteros
  reales con T y contrasta la resta por prefijo, los momentos y las
  tablas acumuladas con aviso. Hasta 389 contrasta los dos tipos
  de terminación de los 137 relojes en sentido inverso.
  [Salida](CodexBControl.txt) y [huellas](CodexBHuellas.txt).
* Requiere g++ con enteros de 128 bits, GMP y GMPXX de 64 bits en
  orden de bytes pequeño primero, Python 3.10 o posterior y Lean
  4.35.0-rc2 para la parte formal. Desde el HP, elegir para el
  recuento un directorio de trabajo local que aún no exista.

```bash
lab="$HOME/lab_A"
dir="$lab/codexB/CodexBGlobal"
bash "$dir/CodexBReplicar.sh" "$HOME/trabajoB/CodexBGlobal_recuento"
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 python3 -I -B "$dir/CodexBFormal.py" \
  --laboratorio "$lab" --temporal "$HOME/trabajoB"
```
