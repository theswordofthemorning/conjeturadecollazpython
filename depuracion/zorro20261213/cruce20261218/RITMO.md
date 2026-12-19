# Hasta dónde se puede seguir el ritmo

[Lectura de Banthia](LECTURA.md) · [Dos relojes](LIBRES.md) · [Salón largo](SALON_LARGO.md)

Un número positivo con \(K=\lfloor\log_2 x\rfloor\) ofrece un primer
tramo de K paridades que se deja contar por residuos. Para ir más lejos
hay que controlar qué orígenes \(x\) pueden alimentar una visita mala
en un valor posterior \(z\). Aquí se hace esa cuenta antes de volver a
leer en \(z\).

## Las dos velocidades

Escribir \(T(y)=y/2\) en los pares y \((3y+1)/2\) en los impares.
\(C\) usa \(3y+1\) en los impares. Los relojes empiezan en cero.
Para \(i\) pasos de T, \(w_i(x)\) cuenta los impares de las entradas
\(0,\ldots,i-1\). El reloj clásico correspondiente es \(i+w_i(x)\).
Poner

\[
 d=\ln 2-\tfrac12\ln 3,\quad v=\tfrac13\ln(4/3),\quad
 L(h,b)=200\sqrt{(h+1)b}+2\cdot10^9(h+1),\quad
 E_x=2L(\lfloor\log_2 K\rfloor,K).
\]

En Lean se usa `Nat.log`, con valor 0 en 0. Los pocos tamaños pequeños
se pueden incluir en las excepciones. En toda esta nota «salvo peso finito»
significa que la suma de \(1/x\) sobre los positivos excluidos converge.

**Para T.** Salvo peso finito, hay un \(t\) con \(T^t x<K^{30}\) y
para cada \(i\le t\), incluidos los dos extremos, se tiene

\[
 |\ln T^i x + d i-\ln x|\le E_x,\qquad |2w_i(x)-i|\le E_x.
\]

**Para C.** Con \(R=2E_x+30\ln K+3\), salvo peso finito hay un \(s\)
con \(C^s x<K^{30}\), \(|v s-\ln x|\le R\) y
\(|\ln C^j x+v j-\ln x|\le R\) para todo \(j\le s\).
La prueba usa el cambio de reloj exacto y cubre también las entradas
intermedias de un paso impar. Como \(E_x/\ln x\to0\), la estimación
tiene contenido a escala logarítmica para tamaños suficientemente grandes.
La barrera depende del origen.

Los enunciados formales son `Ritmo.serie` en [Treinta](lean/Treinta.lean)
y `Ritmo.serieC` en [PasoClasico](lean/PasoClasico.lean).
La extensión a errores de **cada ventana** y tramos de los tres ciclos
está en [Salón largo](SALON_LARGO.md).

## Por qué se puede reanudar la lectura

1. **Elegir dónde cortar.** En una fecha \(t\) de mínimo hasta entonces
   de \(149w_t-94t\), todos los sufijos de longitud \(j\) tienen un
   número \(k\) de impares con \(149k\le94j\). La ganancia
   \(3^k/2^j\) es a lo sumo \((19999/20000)^j\). Al sumar los términos
   de redondeo resulta \(g x\le z=T^t x\le g x+5000\), con
   \(g=3^{w_t}/2^t\le1\). Para \(x<2^H\) y \(z\ge5001\), \(t\le14900H\).
   Véase [Ritmo](lean/Ritmo.lean).
2. **Un bloque en cada corte.** Para \(z\ge10000\), con
   \(b=\lfloor\log_2 z\rfloor\), exigir
   \(|2w_i(z)-i|\le8\sqrt{(h+1)b}\) en todo \(i\le b\).
   `Limpio` exige esto en cada corte. Si \(b\ge65536(h+1)\) se
   encuentra un nuevo corte en los primeros \(b\) pasos con altura
   binaria a lo sumo \(9b/10\). Para alturas menores sirve la cota
   de tiempo. El presupuesto \(L(h,b)\) absorbe los bloques concatenados
   porque \(9\sqrt{(h+1)b}+L(h,b')\le L(h,b)\) para \(10b'\le9b\).
   Se controla así todo el perfil hasta cualquier corte con valor
   \(\ge15000\).
3. **Garantizar el siguiente corte.** `Despejado m` exige que en cada
   corte con \(z\ge2^m\) reaparezca un mínimo en los \(b\) pasos
   siguientes. Con las dos condiciones y \(m\ge14\), se sigue hasta
   bajar de \(2^m\). El último tramo lleva el error total a lo sumo
   a \(2L(h,K)\). Véanse [CorteRitmo](lean/CorteRitmo.lean) y
   [PerfilRitmo](lean/PerfilRitmo.lean).

## Pagar las excepciones una vez por origen

Para \(z\ge10000\) y fecha y peso fijos los posibles \(x\) están
en un intervalo de longitud a lo sumo \(5000/g\). Sumar \(1/x\)
cuesta como máximo \(10002/z\). Si \(|2w_t-t|\le D\), hay como
máximo \(D+1\) pesos a considerar y \(14900H+1\) fechas.
Si hay más de un testigo se puede elegir uno por origen.

- Para un fallo de `Limpio` se toma \(D=14900H\). Aplicando el control
  de Banthia `Curve.deviation_count` tras desplazar la octava al
  período que empieza en cero, la suma de \(1/z\) sobre los posibles
  receptores malos es a lo sumo \((H+14)2^{-16h}\).
- Si se tiene `Limpio` y falla `Despejado m` se toma \(D=L(h,H)\).
  Para el receptor malo se exige \(149w_i(z)>94i\) desde \(i=1\)
  hasta \(b\). La suma de \(1/z\) cuesta a lo sumo
  \(\rho^m/(1-\rho)\), con \(\rho=0{,}96593625\). Se usa la
  desigualdad \((1+94/55)^{149}\le(2\rho)^{149}(94/55)^{94}\).

En la banda \(4^h\le K<4^{h+1}\) elegir \(h\ge1\),
\(H=4^{h+1}\) y \(m=60h\). Se tiene \(2^m\le K^{30}\).
Después de cobrar las fechas y los pesos el coste queda a lo sumo

\[
 c_1(1/1024)^h+c_2(h+1)(8\rho^{60})^h.
\]

Las constantes figuran en [SumaRitmo](lean/SumaRitmo.lean).
Importa mantener la precisión de \(\rho\). El factor \(8\rho^{60}\)
está entre 0,999995097 y 0,999995098. La convergencia es lenta.
Ver [TarifaRitmo](lean/TarifaRitmo.lean) y [CortesLimpios](lean/CortesLimpios.lean).

## Coeficientes que se eligen después de ver el parámetro

Para un parámetro \(u>0\) escribir \(k=\lfloor\log_2 u\rfloor\).
Fuera de un único conjunto con \(\sum 1/u\) finita, simultáneamente
para todo \(h>0\) con \(k<2^h\) y todas las formas \(x=au+b\) de
coeficientes naturales con \(a>0,\ a+b\le2^h\), se obtiene el perfil
de T anterior con barrera \(2^{120h}\) y error \(E(h,u)=2L(h,k+1+h)\).
Si \(h=o(k)\), este error es \(o(\ln u)\).

En efecto, \(x<2^{2^{h+1}}\). Ahora el coste de los fallos en \(x\)
queda acotado por una constante por \((1/16)^h\). Se paga un factor
\(2^h\) al pasar a \(1/u\) y como máximo \(4\cdot4^h\) por las formas.
La razón final es \(1/2\). Véanse [PasoMovil](lean/PasoMovil.lean),
[TodasAfines](lean/TodasAfines.lean), [ReservaMovil](lean/ReservaMovil.lean)
y [MargenMovil](lean/MargenMovil.lean).

[Control independiente](control/relojes.py) con racionales para las
tasas y la serie de los logaritmos, y con dos descripciones de los
mínimos en las primeras K entradas de \(1\le x<2^{15}\).
Se cotejaron 188.679 mínimos, incluidos los empates y el índice cero.
[Salida compartida con los dos relojes](evidencia/relojes.txt).
