# Codex B · Los cinco padres de peso 16 con tritos sin límite

20 de diciembre de 2026 · HP · [Prueba de partida](../CodexBGlobal/CodexBGlobal.md) · [F4-256](../../depuracion/fase4_20261218/FIN_DE_RACHA.md) · [F4-261](../../depuracion/fase4_20261218/CEROS_AISLADOS.md)

**Prueba escrita y recuento exacto externo.** En los cinco padres de
peso inicial 16, incluso permitiendo **cualquier cantidad adicional
de tritos**, quedan más de 100 casillas por mil millones resistentes
a todo árbol finito de bits y tritos que termine por D o por L y R.
Se permite cualquier reloj del visitante. Se exige cerrar la casilla
entera de 373 bits. La afirmación no impide contabilizar partes de
ella a otra resolución binaria.

Raíz → \(P_r(t)=r+589824t,\ r=65536a-1,\ a=1,4,5,7,8\) →
subfamilia fijando 373 bits y **cualquier** \(b\ge0\) tritos de t.
El paso de x en la subfamilia es \(2^{389}3^{b+2}\). Las cotas
inferiores de la última columna son simultáneas para todos los b.
Los [valores redondeados hacia fuera](CodexBInfCotas.txt) se
expresan por mil millones de casillas del padre.

| Padre | Mínimo con S a 14 tritos | Coste máximo nuevo al cortar en 407 | Mínimo universal, descontada también la cola |
|---:|---:|---:|---:|
| 65535 | 109,004462226151 | 5,007829159618 | 103,804070642325 |
| 262143 | 126,079540555361 | 4,776075103441 | 121,110903027713 |
| 327679 | 121,924056423829 | 5,742873510336 | 115,988620489285 |
| 458751 | 126,370454447951 | 4,935666925229 | 121,242225098514 |
| 524287 | 106,978596585005 | 5,591969921788 | 101,194064239009 |

La cola común cuesta a lo sumo 0,192562424209 por mil millones.
[Fracciones exactas](CodexBFracciones.txt). El 99,99999 % requiere
dejar por debajo de 100 por mil millones. El resultado fija un límite
del método y el corte. No retira padres ni decide Collatz.

## 1. Qué se conserva de la cuenta anterior

Usamos \(T\) tras 1, \(J=389,\ W=w_J(x)\ge248,\ Z=T^J x\).
Los símbolos \(E_i,R_i,C=5/8,\Delta=2^{16}/3^{17}\) y el piso
\(P(j)=\min\{w:3^w>2^j\}\) son los de
[CodexBGlobal, §§1–2](../CodexBGlobal/CodexBGlobal.md).
Toma un paso par por \(x/2\) y uno impar por \((3x+1)/2\).
S significa que no existe pase a **ninguna** banda
\[
  V=3^h(Z+1)-M,\quad 1\le M\le2^h,\quad v=W+h .
\]
En un pase hay \(d,y\ge0,\ T^d y=V,\ p=w_d(y)\le v+u\) con
\(u=b+2\), precio \(\lambda=2^{d-J}3^{v-p}\le1\) y, en el empate,
\(y<x\). La invariancia en la casilla permite usar representantes
grandes al hacer cuentas por congruencias.

La prueba anterior escoge columnas de t módulo \(3^{14}\).
Antes de restar los desplazamientos cortos no nulos, **en cada
columna admitida** garantiza al menos una proporción
\(\beta=\text{base}-\text{largas}\) de las \(2^{373}\) palabras
de x. Así \(138\cdot10^{-9}<\beta<140\cdot10^{-9}=B\).
Todas las condiciones usadas para ese subconjunto se mantienen al
añadir tritos. Incluyen la exclusión de los seis rivales virtuales
de desplazamiento cero y g positivo de la sección 3.2 anterior.
Se trata de un argumento de cardinalidad, sin elegir las palabras
una por una.

Si sobre una columna refinada los distintos motivos de pérdida
tienen proporciones a lo sumo \(c_i\), se puede cargar **como
máximo B por motivo**, pues
\[
     \max(0,\beta-\sum_i c_i)\ \ge\
             \beta-\sum_i\min(c_i,B).
\]
Si alguno rebasa B, la derecha es no positiva. Si ninguno lo rebasa,
vale la resta ordinaria. Usamos esto al acotar las pérdidas nuevas,
conservando íntegras las antiguas. Sobre las columnas ya apartadas
sólo descontamos, sin atribuirles saldo inicial. No se supone
independencia entre visitas, tritos ni recorridos.

## 2. Las dos rutas en el mismo prefijo

Antes de añadir tritos, se afina el coste corto de siete estados
\((g,D)\), con los significados de
[CodexBGlobal, §3](../CodexBGlobal/CodexBGlobal.md).
Para cada uno se sigue a x y a Y a la vez, con
\(X=T^{16}x,\ Y+1=(X+1-D)/3^g\). Se recorren los primeros
26 bits de t. El recorrido conjunto es el mismo, como conjunto
indexado por palabras, en todas las columnas donde se presenta
ese estado. En efecto \(X+1=3^{16}(a+9t)\) y \(a+9t\)
recorre todos los residuos módulo \(2^{26}\) en cualquier columna.
La división por \(3^g\) en Y es entera para estos siete estados.
Las paridades hasta el corte quedan determinadas por esos bits,
y el resto módulo tres de Y al inicio es fijo.

Se descarta el prefijo de x con las mismas condiciones de poda
de la cuenta anterior, incluidos los seis rivales virtuales. Sobre Y
se conserva el piso y el aviso de signo. Para \(g=6\) en fecha
efectiva 16 aún no se aplica el piso ni hay aviso pendiente. El
primer paso es necesariamente impar. La energía normalizada G se
cuenta desde fecha 16. Se requiere
\[
       U_D-\Delta\le G\le U_D+C,\qquad U_D=65536D/3^{16}.
\]
Hasta fecha efectiva 42 se calcula la energía exacta de cada ruta.
Desde ahí el aporte de cada par se redondea abajo en unidades de
\(1/1024\). Para contar Y se amplía el extremo inferior en 150
unidades, como en la prueba de partida. Para x se usa sólo la
condición superior \(E_J\le C\), además del peso y el piso.
Para cada prefijo se toma el **menor** de los dos recuentos superiores
de sufijos. Es válido por la biyección binaria de cada ruta por
separado. La tabla de x puede incluir sufijos que la selección
anterior hubiera omitido.

Se toma el mínimo de este nuevo mayorante y el antiguo en cada
estado y se aplican las mismas uniones de columnas que antes.
[Recorrido con enteros](CodexBParejas.cpp) y
[recuentos](CodexBParejas.txt), en el orden g, D, prefijos,
número máximo de palabras completas. La primera columna numérica
de la tabla de resultados incorpora esta mejora.

## 3. Toda visita nueva tiene uno de dos cortes

Supongamos S a \(u=16\) y un pase a precisión mayor. Fijar su
destino V y escoger el menor reloj d a esa precisión. Entonces
\(p\ge v+17\). Por el [arranque del mínimo](../CodexBGlobal/CodexBMinimo.lean),
\(\lambda\ge2/3\), así que \(d\ge J+27\).

Conservar los últimos \(J+18=407\) pasos. Llamar z a la entrada del
sufijo y \(v+q\) a su peso, admitiendo q negativo. Su precio
\(\Lambda=2^{18}/3^q\) es al menos uno porque, de ser menor,
el propio sufijo daría un pase más corto. Por tanto \(q\le11\).
Hay dos posibilidades.

* Si \(2\le q\le11\), se usa este corte.
* Si \(q<2\), retroceder desde el final hasta completar el impar
  inverso número \(v+2\). El sufijo resultante comienza en impar,
  tiene \(J+c\) pasos con \(c\ge19\) y se usa \(q=2\).

[CodexBCorteAlto.nueva](CodexBCorteAlto.lean) demuestra en Lean
esta disyunción, incluida la existencia de la segunda posición.
En ambos casos usaremos c para el exceso de reloj del sufijo y
\(\Lambda=2^c/3^q>1\).

## 4. Coste de lo que falta antes de z

La identidad de energía del sufijo dice
\[
 z+1+E_{J+c}(z)=\Lambda(x+1+A),\qquad
 A=E_J(x)-R_J(x)(M-1)/3^h,\qquad -\Delta\le A\le C.
\]
Escribir \(s=\lfloor\Lambda(x+1)\rfloor-1-z\).
Al fijar \(t\bmod 3^{q-2}\) y s, los primeros \(16+c\) bits de z
quedan determinados. Aumentar t en \(3^{q-2}\) aumenta z en
\(2^{16+c}\). Para una palabra inversa concreta de longitud l y peso i
que termine en z, la condición sobre z es una clase módulo \(3^i\).
En efecto, cada palabra directa selecciona un único origen módulo
\(2^l\) y los destinos avanzan en \(3^i\). La clase necesaria de z
selecciona por tanto **una** extensión de i tritos de t. Su coste
condicional es como máximo \(3^{-i}\). No depende del resto binario
de t. Si la palabra corresponde al pase real, \(q+i\le u\) y hay
precisión suficiente para esta cuenta.

Recorriendo la parte que falta desde z hacia atrás, la primera
desigualdad
\[
                         3^{q+i}>2^{c+l}
\]
tiene que darse justo al completar el visitante. Antes implicaría
un pase más corto. En la llegada completa no hay empate porque
\(c+l>0\). Además \(q+i\ge17\).
Las palabras de primer cruce son incompatibles por prefijo.
Multiplicar \(3^{-i}\) por \((3^i/2^l)^2\) da
\((3/4)^i(1/4)^{l-i}\). La suma de estos pesos es a lo sumo uno.
Así el coste de todas las posibilidades para cada z es a lo sumo
\(\Lambda^{-2}\).

Para c igual a 18 se mejora esa cota hasta profundidad 200.
En cada nivel se cuentan los caminos todavía sin cruce por peso
\(w=q+i\). Un primer cruce aporta \(3^{q-w}\) por palabra si \(w\ge17\).
Si \(w\le16\) se descarta. En el último nivel cada camino sin cruce
aporta como máximo
\[
                 3^{q+w}/4^{18+200}.
\]
Es su coste hasta allí por la cota del resto. El resultado se llama
\(F_q\). [Primeros cruces y residuo](CodexBCruces.txt).
La misma cuenta ponderada puede hacerse por recursión entera en
escala \(a^2\,12^n\) para precio \(a/b\) y n niveles pendientes.
[CodexBKraft.lean](CodexBKraft.lean) acredita la cota y que refinar
sólo la reduce. La interpretación de las palabras y la suma sobre
los enteros son parte de la prueba escrita.

## 5. Los recuentos a 407 y la cola infinita

En todo prefijo de z se tiene \(R_i(z)\le\Lambda\), pues de otro
modo quedaría un sufijo de precio estricto. Cada par aporta a lo
sumo \(\Lambda/2\) a E. Hay a lo sumo \(141+c-q\) pares. Por tanto
\[
 -\Lambda C\le \Lambda(x+1)-1-z
       \le \Lambda\big((141+c-q)/2+\Delta\big).
\]
Los pisos de ambos extremos limitan el entero s.

### Caso c igual a 18

Para cada q de 2 a 11, cada resto de t módulo \(3^{q-2}\) y cada s
en el intervalo se prueba el prefijo de z de 34 pasos. Aquí z
puede ser par. Se ignora el aviso hasta haber leído al menos un
impar del sufijo. Desde ese momento el resto módulo tres queda
determinado por la palabra, y se activa el aviso al cumplirse
\(\Lambda 3^{w_i(z)-1}<2^i\). En efecto, la desigualdad corresponde
al prefijo completo del visitante mínimo, ya que se cancelan el
peso y los pasos anteriores a z. El aviso conserva la misma
justificación de [CodexBMinimo.aviso](../CodexBGlobal/CodexBMinimo.lean).

Alinear \(X=T^{16}x,\ Y=T^{34}z\) con
\[
 g=16+q-w_{34}(z),\quad D=3^{(-g)_+}(X+1)-3^{g_+}(Y+1),\quad
 U_D=2^{16}D/3^{16+(-g)_+}.
\]
El piso da \(-16\le g\le5\). Por la misma cancelación de energía
de la sección 3 de la prueba de partida, la suma G de la parte
restante, normalizada con peso inicial \(16-g\), satisface
\[
 G=U_D+A,\qquad 0\le G\le(159-q)/2.
\]
D es independiente de los bits restantes. En la columna ternaria
fija Y varía en un paso impar para los siguientes 373 bits.
Para \(D=0,\ g>0\) ya se han excluido todas las posibilidades por
los seis rivales virtuales. Para \(D=0,\ g\le0\) se carga el máximo B.
En los demás casos se usa el número de palabras de Y con el piso,
el aviso desde fecha efectiva 16, peso final al menos 248 y
\(U_D-\Delta\le G\le U_D+C\). Se puede olvidar cualquier aviso
heredado al llegar a 16. El error al redondear los pares hacia abajo
en escala 1024 está cubierto por \(159-q\) unidades en el extremo
inferior. Se agrupa entero el desborde de la tabla si la franja
lo toca.

Se limita cada recuento binario por \(\lceil 2^{373}B\rceil\).
Denotar por \(N_{a,q}\) la suma sobre restos de t y s.
El coste por padre de todo el caso es a lo sumo
\[
           \sum_{q=2}^{11}\frac{F_q N_{a,q}}{2^{373}3^{q-2}} .
\]
La columna de la parte inversa depende de q, del resto y de s,
pero la restricción binaria sólo necesita esos mismos datos y los
373 bits. Por eso se multiplica el coste de la sección 4 tras
fijar esos datos. [Programa](CodexBAltas.cpp) y
[50 filas](CodexBAltas.txt) con a, q, módulo, número de candidatos
cargados, cuántos de desplazamiento nulo, cuántos se excluyeron
por rivales de desplazamiento nulo, carga de los nulos y suma.

### Caso q igual a 2 y c desde 19

En este corte z es impar. Como \(q=2\), la parte fraccionaria
de \(\Lambda(x+1)\) y la paridad de su parte entera no dependen de t.
Por la ventana anterior el número de valores posibles de s es a
lo sumo
\[
            1+\tfrac{\Lambda}{2}\big((139+c)/2+\Delta+C\big).
\]
Por cada s el coste ternario es a lo sumo \(\Lambda^{-2}\).
Se permite perder toda la columna por tal causa, cargando B.
Sumando para \(c\ge19\), con \(L=2^{19}/9\), resulta la cola
\[
             B\left(\frac4{3L^2}+\frac{80+\Delta+C}{L}\right).
\]
Se han usado las dos series geométricas y la suma de \(j/2^j\).
Los pasos arbitrariamente largos de ambas partes de la visita
quedan incluidos.

## 6. Qué se concluye en cada nivel

[CodexBInfinito.py](CodexBInfinito.py) usa fracciones exactas
y comprueba primero que se recuperan los saldos de partida sin
las siete mejoras. Después aplica la resta por columna y las dos
cotas anteriores. Resulta el mínimo universal de la tabla, para S
a cualquier precisión fija \(u\ge16\), siempre dentro del mismo
conjunto de palabras altas con \(W\ge248\).

Para cada una de las \(2^{373}\) palabras binarias, los conjuntos
ternarios con S son decrecientes al subir u. La medida uniforme de
su intersección alcanza por tanto la misma cota inferior al promediar
sobre las palabras. En cualquier nivel b, las casillas que contienen
una parte de medida positiva de esa intersección ocupan al menos
esa proporción, pues todas pesan igual. El argumento incluye
\(b<14\).

En cada una de ellas se puede elegir una columna hasta la máxima
precisión de cualquier árbol finito propuesto, y leer unos hasta
superar su máxima profundidad. S excluye D y R y se conserva al
leer esos unos. Un cierre anterior habría persistido. Se usa
[el argumento de F4-261](../../depuracion/fase4_20261218/lean/BandasLibres.lean)
y la realización de palabras de
[F4-243](../../depuracion/fase4_20261218/lean/ReservaSigno.lean).
El entero puede cambiar al variar el árbol.

## 7. Reproducibilidad

* [CodexBTablas.cpp](CodexBTablas.cpp) implementa las distribuciones
  acumuladas por polinomios enteros en base \(2^{384}\).
  Cada coeficiente está acotado por \(2^{373}\).
  Los 34 vectores anteriores de peso 10 a 26 se reproducen byte a byte.
  [Lectura de las tablas](CodexBComun.hpp).
* [CodexBContraste.cpp](CodexBContraste.cpp) bifurca por paridades de x,
  propaga diferencias y reconstruye D a partir de los bits bajos de z.
  Las dos rutas principales bifurcan por bits de t y trabajan con
  enteros positivos. Se comparan las siete filas de prefijos y las
  50 de estados altos. Los dos cálculos usan las mismas tablas
  acumuladas. También se probó el contraste con el control de
  comportamiento indefinido de g++.
* [CodexBCruces.py](CodexBCruces.py) reproduce los diez costes
  mediante la recurrencia entera y prueba 262140 inversiones
  pequeñas. [Huellas](CodexBHuellas.txt) y [salida](CodexBPruebas.txt).
  Los ficheros binarios se generan en el HP.
* [Control Lean](CodexBLean.txt) con fuentes de Astra copiadas a
  un directorio temporal. Los dos módulos prueban los lemas de corte
  y las cotas de la recurrencia. Los recuentos, el argumento de
  columnas y el saldo conjunto se verifican fuera de Lean.
* Mismos requisitos de [la prueba inicial](../CodexBGlobal/CodexBGlobal.md).
  El directorio de recuento debe ser nuevo y local.

```bash
lab="$HOME/lab_A"
dir="$lab/codexB/CodexBInfinito"
bash "$dir/CodexBRepetir.sh" "$HOME/trabajoB/CodexBInfinito_recuento"
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 python3 -I -B "$dir/CodexBFormal.py" \
  --laboratorio "$lab" --temporal "$HOME/trabajoB"
```
