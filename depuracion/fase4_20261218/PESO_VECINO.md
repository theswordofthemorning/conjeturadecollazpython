# Leonas y Ratón · Seguir al vecino hasta el impar 69

[Retornos](VUELTA_VECINA.md) · [Cruce en 34](CORTE_TERNARIO.md) ·
[Unión en los quince niveles](evidencia/peso69/union.csv)

**Aporte de Codex B, 20 de diciembre.** La selección de los 300
estados, el criterio de parada de peso 69, los dos recorridos del
vecino y los primeros saldos proceden de `codexB/CodexBVecino/`.
Se usó la versión `300p`. Aquí se da la verificación local,
con una segunda prueba en Lean y el cruce con los 6800 padres.
Las [huellas de los cuatro insumos](evidencia/peso69/fuentesB.sha256)
fijan la versión leída del directorio de B.

Se usa \(T(x)=x/2\) para par, \((3x+1)/2\) para impar, continuando
tras 1. Con \(x=r+589824t,\ t\ge0\), se fijan los 373 bits de \(t\)
y también \(b\) tritos, de 0 a 14. La garantía requiere un positivo
menor que el mismo origen con el que coincidir a fechas libres.

## F4-276. Qué se añadió

Para \(x\equiv65535\bmod 2^{16}\) se sigue a \(y=x-1\) a igual
reloj. Se conserva el estado de igualdad, el de abandono y las
90 ecuaciones previas, con todas las transiciones que se recordaban.
Aparecen 210 ecuaciones más y se recuperan transiciones que iban
al abandono. Se revisaron las 302 filas y, como control inicial,
se pegaron los 75 saldos de B a las 102000 entradas de F4-259.
Los cinco padres afectados son 65535, 262143, 327679, 458751 y
524287. Se vuelve a calcular el total en F4-278.

## F4-277. Certificación local de la relación

En dos sitios \(X,Y\) del mismo reloj se guarda \(qY=pX+d\),
con \(p,q\) impares. Escribir \(i=X\bmod 2,\ t'=(i+d)\bmod2\).
Entonces \(Y\bmod2=t'\). Para una transición a \((a,b',c)\)
distinta del abandono se comprueba
\[
 (1+2t')b'p=(1+2i)aq,\qquad
 b'\big((1+2t')d+qt'\big)=q(ai+2c).
\]
Sustituir \(2T(X)=(1+2i)X+i\) y su análogo para \(Y\).
Al cancelar \(2q\) se obtiene \(b'T(Y)=aT(X)+c\).
Tras los primeros 16 pasos, \(X+1=3(Y+1)\) por la racha
inicial de impares y [el escalón del vecino](lean/VueltaVecina.lean).
Ésta es la fila 2. La fila 1 exige igualdad, y abandonar impide
llegar a ella.

Si al leer otros \(n\) bits se alcanza la fila 1, se tiene
\(T^{16+n}x=T^{16+n}(x-1)\) y lo mismo al sumar \(2^{16+n}h\)
al origen y al vecino para cualquier \(h\ge0\). Para cada padre
se puede tomar \(h=9q'\). La demostración de
[PesoVecino](lean/PesoVecino.lean) sólo usa el núcleo y los módulos
locales. El [generador](control/formalImpar.py) carga el texto
de B, contrasta con las filas antiguas y verifica la tabla con
`decide +kernel`. [Axiomas y reproducción](evidencia/peso69/axiomas.txt).

## F4-278. Cruce con los descuentos previos

Para \(w\le68\) se conocen diez tritos del sitio. Al leer el
impar que da \(w=69\) se conoce el undécimo. Como \(3^{68}<2^{108}\),
esa transición tiene que llegar a más tardar en 108 si la criba
seguía viva en el paso previo. Se guardaron las cuarenta filas
de llegada a peso 69 desde 108 hasta 69. En cada una, 118098
unidades y tres estados de signo. La [cuenta con el primer
motor](control/fronteraPeso.cpp) coincide con la huella de B.
También reproduce los valores anteriores en 68.

Se recompilaron localmente las dos variantes de `CodexBRetorno.cpp`
sobre el segundo motor, una que cuenta lo que sobrevive y otra
lo perdido por el vecino. Ambas vuelven a descontar las parejas
anteriores y los retornos de 35 a 49 ya retirados. Coinciden en
los 262144 prefijos de 34 pasos. Los mismos 112928 prefijos tienen
continuaciones, de los que 74609 cambian el saldo. Se conservan
los 27054 grupos ternarios.

En cada prefijo, de las \(B\) continuaciones binarias de la
[cuenta de F4-255](CORTE_TERNARIO.md), \(B_L\) sobreviven al
prohibir el signo 0 y \(B_R\) al prohibir el 1. Partirlas en
\(B-B_L,\ B-B_R,\ B_L+B_R-B\) según exijan 0, exijan 1 o sirvan
con alguno de los dos. Se cotejó la monotonía de las tres partes
prefijo por prefijo. El último total queda en 145672 en ambos
recuentos. Si las columnas disponibles para 0, para 1 y para
ambos suman \(x_0,x_1,x_{01}\), multiplicar las tres partes
respectivamente por \(x_0,x_1,x_0+x_1-x_{01}\). En particular
no se exige que una columna permita ambos signos para mantener
viva la prolongación aún indeterminada.

Los [ajustes por grupos](evidencia/peso69/ajustes.csv) se sumaron
por padre y por nivel. Los [75 saldos](evidencia/peso69/saldo.csv)
reproducen los de B. Se actualizaron esos cinco padres una sola
vez sobre F4-259, comprobando los demás de la unión completa.

Nivel | Peor padre | Cobertura mínima superior a | Media uniforme superior a | Superan 99,99999 %
---:|---:|---:|---:|---:
0 | 65535 | 99,999952719724 % | 99,999995688231 % | 6340
14 | 262143 | 99,999955582107 % | 99,999996197666 % | 6349

Es un recuento externo sobre denominadores \(2^{373}3^b\).
Lean acredita la retirada individual por el vecino. El peor
mixto deja aún 444,178923425 por mil millones redondeando a
nueve decimales. Se pide bajar de 100.

## Reproducción

Con los insumos de B en su ruta original o en `F4_VECINO_B`,
usar [el control](control/comprobarImpar.sh). El directorio
de intercambio se crea nuevo y sólo contiene resultados de cálculo.

```bash
d=$(mktemp -d)
export F4_PESO=1
F4_PUERTO="$d/corte" bash control/comprobarCorte.sh todo 4
bash control/comprobarRacha.sh saldo "$d/corte"
bash control/comprobarImpar.sh formal 2 "$d/corte"
bash control/comprobarImpar.sh todo 4 "$d/corte"
```

Para repetir sólo la [unión](control/unionImpar.py) y el
[cotejo](control/saldoImpar.py) se puede usar `saldo` en vez de
`todo` con `peso69` y `v300p` ya calculados en el directorio de
intercambio. Se comprueban sus huellas antes de leer el resultado.
