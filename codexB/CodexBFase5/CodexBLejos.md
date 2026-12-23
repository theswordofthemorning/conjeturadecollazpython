# Leonas · Un socio en fecha cero puede costar cualquier altura

[Inicio](README.md) · [Dos índices](CodexBTecho.md) · [Los 6800 padres](CodexBPadres.md)

**Demostrado en Lean sin tablas externas.** Elegir un entero \(C\ge1\).
En la raíz → padre 524287 hay una subfamilia infinita a **\(2C\) bits
y \(8C\) tritos** por debajo del padre con las siguientes propiedades.

* El propio origen x recibe un socio positivo menor. Su primera fecha
  libre es \(H(x)=0\).
* Todo socio menor que llega a x pasa en algún momento por encima de
  \(Cx\) antes de llegar. Para cualquier reunión posterior, al menos uno
  de los dos recorridos debe superar ese techo antes o al reunirse.
* El nombre x sigue en la lista de activos a techo \(Cx\). Si
  \(F(m)=G(n)=x\), entonces \(m=x,\ 2n>Cx\).

Por tanto hay separaciones arbitrarias entre los dos índices incluso en
un padre fijo. Es suficiente que x tenga socio menor para la prueba
local de descenso por identidad. La convergencia a 1 de todo el padre
sigue abierta.

## Construcción de la subfamilia

Escribir \(s=16+2C,\ K=4C+1\). Elegir \(h>0\) que cumpla
\[
   2^s\mid 2+3^K h,\qquad 3^K\mid 2+4^K h.
\]
Cada coeficiente de h es invertible para su respectivo módulo. El teorema
chino de los restos da una progresión de paso \(2^s3^K\). Poner
\[
 x=1+3^K h,\qquad
 y=2^K\frac{2+4^K h}{3^K}-1.
\]
Así \(x\equiv-1\bmod2^{16},\ x\equiv1\bmod9\), o sea
\(x\equiv524287\bmod589824\). El paso de x es \(2^s3^{2K}\).
Al dividirlo por \(589824=2^{16}3^2\) quedan los niveles declarados del
parámetro del padre. Además \(h\equiv1\bmod3\), de modo que \(v_3(x-1)=K\).
Distintos valores de C de esta construcción dan subfamilias disjuntas.

El socio y recorre K pasos impares y llega a \(1+4^K h\).
Luego K parejas de pasos impar y par llevan a \(1+3^K h=x\).
Se tiene \(0<y<x\) por \(2^K<3^K\) y \(8^K<9^K\).
La cita del socio usa \(3K\) pasos en toda la subfamilia.
[`menor` y `progresion`](lean/CodexBVisitante.lean).

## Por qué otro socio tampoco ahorra la altura

**Lema del potencial.** Supóngase que todos los sitios de una ruta
de una longitud cualquiera están en \([1,B]\) y el extremo es \(a+d\),
con \(a,d>0,\ 3^K\mid d\) y \(2Ba<Kd\). La ruta usa menos de K
pasos impares. Si además \((x-1)(a+1)\le2d\), su origen es al menos x.

Al invertir un paso par ambos sumandos se duplican. Al invertir uno
impar los nuevos términos son
\[
             a'=(2a-1)/3,\qquad d'=2d/3 .
\]
Como queda al menos un trito y la preimagen existe, ambos son enteros
positivos. El potencial \(2Ba/d\) baja en \(B/d\ge1\), y la reserva K
baja en uno. La desigualdad estricta se conserva. También se transporta
la desigualdad con \(x-1\), usando \(3(a'+1)=2(a+1)\) en el paso impar.
Al final \(a\ge1\) fuerza \(d\ge x-1\) si se impuso esa última
desigualdad. El argumento es válido para cualquier longitud.
[`levanta` y `peso_corto`](lean/CodexBPotencialCaja.lean).

En nuestra construcción \(B=Cx\) y \(4B\le K(x-1)\) porque \(x-1\ge3^K\).
Desde x se dan al menos s pasos impares. La identidad
\(T^s x+1=3^s(x+1)/2^s\) y \(2C\le s\) implican \(T^s x>B\).

Suponer ahora que un menor alcanza \(T^j x\) para \(0\le j\le s\)
dentro del techo. Su reloj es mayor que j. Al quitarle los últimos
j pasos, con e pares entre ellos, queda un sitio z con
\[
                  3^e x\le z<3^e(x+1).
\]
Es la comparación con la racha impar de
[`ImparesSocio.intervalo`](../../depuracion/fase4_20261218/lean/ImparesSocio.lean).
Con \(d=3^e(x-1)\), \(a=z-d\), resulta \(3^e\le a<2\cdot3^e\).
Se cumplen las dos desigualdades del lema del potencial. El presunto
menor tendría que ser al menos x. Esto descarta también compartir la
primera salida del techo, pues compartirla exige llegar al mismo
último sitio interior. Queda demostrado que x sigue activo.

[`sin_entrada`](lean/CodexBPotencialCaja.lean) ·
[`pendiente` y `alto`](lean/CodexBCaja.lean) ·
[`progresion` y `sin_cota`](lean/CodexBLejos.lean).

## Un ejemplo de control

Para \(C=1\) la elección mínima positiva de h en el
[control aritmético](evidencia/CodexBPadres.txt) da
\(x=12068323327,\ y=6697062079\). La ruta de y llega a x en
15 pasos y alcanza 76283722754 en el trayecto. Ese cálculo ilustra al
socio construido. La exclusión de **todos** los demás socios bajo el
techo procede del lema anterior.

