# Leonas y Ratón · El primer signo después de dos pasos más

[Vecino hasta el impar 69](PESO_VECINO.md) · [Cinco restos](CASAS_TRITOS.md) · [Saldo de los cinco](evidencia/corte36/saldo.csv)

Se mantiene \(x=r+589824t,\ t\ge0\). Usar \(T(x)=x/2\) en
pares y \((3x+1)/2\) en impares, continuando después de 1. En
cada casilla \(t\bmod 2^{373}3^b,\ 0\le b\le14\), se exige para
cada miembro un positivo menor con el que se reúna el mismo origen,
a tiempos libres. Se cambia la fecha de los tres destinos de 34 a
36 exclusivamente en los cinco padres con \(x\equiv65535\bmod65536\).
Se conservan el final en 389 y las restantes pruebas.

## F4-308. Dos visitantes en el primer prefijo que mejora

En los cinco padres el menor resto binario \(a\bmod 2^{36}\) que
añade un descuento para \(b=0\) es 3276799. En
\[
 x=3276799+2^{36}q,\qquad y=2764799+27\cdot2^{31}q
\]
se tiene \(32(y+1)=27(x+1)\), \(0<y<x\) y
\[
 Z=T^{36}x=13467290+3^{24}q,\qquad
 T^{36}(x-1)=T^{31}y=R(Z)=3Z+2 .
\]
Los pesos son 24 en el origen, 25 en el vecino y 22 en el otro
visitante. En la fecha 34 el resto módulo 3 del origen es 2 y el
primer signo, en 35, es 0. En 36 se vuelve a empezar con resto 2
y se puede usar el encuentro futuro con R.

El [piloto en cada padre](evidencia/corte36/piloto.csv) registra
las paridades posibles, los pesos, los relojes y los menores. Los
campos con \(-1\) indican ausencia en la ventana elegida. Se ganan
en cada uno exactamente
`888709008533160198823865744692807194063815260849721008743024088775300777169295102234886756`
casillas binarias de ese prefijo. Son las continuaciones a las que
sólo quedaba el signo 1, incluso después de descontar los retornos
de F4-222 y F4-278. Las dos continuaciones con ambos signos posibles
no entran en esta ganancia.

## F4-309. La primera fecha del vecino

Sean \(T^j u=R(T^j x)\) y \(i\) el primer índice de resto 1 módulo 3
desde \(T^j x\). Mientras el resto sea 2, se conserva la relación de
la derecha por [F4-236](UN_SIGNO.md). Si la paridad en ese índice es
1, hay igualdad a reloj compartido en \(j+i+1\). No la había en
\(j+i\), pues \(3v+1>v\). Una igualdad aún anterior persistiría
hasta entonces.

En el ejemplo, \(i=1+\nu_2(Z+1)\). El primer encuentro de \(x\)
y \(x-1\) ocurre por tanto en \(37+i\) para ese signo. El de los
otros dos relojes usa \(37+i\) y \(32+i\), sin afirmar minimalidad
para la segunda pareja. La espera del vecino no tiene tope ni
siquiera a signo 1 fijado. Para pedir \(a\) unos, un cero y un uno
basta imponer \(3^a(Z+1)/2^a\equiv3\bmod4\). En cada padre se
puede escoger \(q\) en su clase módulo 9 y satisfacer además esa
congruencia, pues el coeficiente de \(q\) es impar.

[Prueba Lean](lean/PrimerSignoVecino.lean) del encuentro y su
primera fecha, con la identidad de los dos visitantes.
[Axiomas](evidencia/corte36/axiomas.txt). La elección por congruencias
y la cuenta del piloto se justifican aparte.

## F4-310. Desdoblar los prefijos sin duplicar los retornos

Se usa la frontera de peso 69 de [Codex B](../../codexB/CodexBVecino/CodexBVecino.md)
en su versión `300p`, reproducida en F4-278. El
[desdoblamiento](control/desdoblarCorte.cpp) importa la parte anterior
al `main` en copia temporal, sin modificar el fichero de B. Las
retiradas de 34, 35 y 36 se extienden como ramas completas al nuevo
corte, verificando que son disjuntas. Para los retornos de 37 a 49 se
resta sólo lo que sobrevive al resto de las pruebas. Se cotejan las
dos cuentas, por permanencia y por pérdida frente al vecino. Se
recupera en ambos casos la tabla de 68.

Quedan **433970 prefijos con continuaciones**, frente a 112928 en
34. Las [listas de los tres destinos](control/firmasLargas.cpp)
coinciden por bandas e inversión. Los enteros intermedios de la
inversión usan 128 bits. No basta guardar los valores parciales en
64, aunque las semillas finales sí quepan. El peso efectivo es a lo
sumo 37 y la longitud más el peso pendiente es a lo sumo 45 en esta
corrida. El valor parcial es menor que \(3^s2^d\), con \(s\) el
peso pendiente y \(d\) la longitud. En cada prefijo se verifican las
hipótesis de F4-305 ya en el representante \(a\ge65535\).

Se obtienen **100590 ternas**, 1459 semillas y 111620 uniones
distintas. Hay 1517 prefijos con visita directa o doble antes de
gastar tritos externos. Coinciden las 502950 filas de
[uniones](control/columnasCorte.cpp) y [marcas](control/contrasteCorte.cpp)
a los quince niveles.

## F4-311. Proyección y saldo

Entre las fechas 34 y 35 ya se resuelve el signo en 138342 ramas
con 0 y 145642 con 1. En 149986 sigue pendiente. Se devuelven los
tres términos al prefijo de 34 por la regla de F4-306.
[La proyección](control/proyectarLargas.py) recupera todos los
valores de la frontera anterior de F4-278 y obtiene la ganancia
sólo por diferencias. [La otra cuenta](control/saldoLargas.py)
reúne primero las ternas idénticas y vuelve a calcular el complemento.

[Prefijos que cambian](evidencia/corte36/cambios.csv) y resto mixto
redondeado a nueve decimales, en partes por mil millones.

Padre | Cambian en binario | Cambian con 14 tritos | Resto mixto
---:|---:|---:|---:
65535 | 5692 | 74916 | 380,482405929
262143 | 5692 | 84219 | 444,156715631
327679 | 5692 | 75441 | 442,205140227
458751 | 5692 | 82789 | 443,369616717
524287 | 6207 | 83439 | 374,631245264

[Unión con los 6795 de F4-307](evidencia/corte36/union.csv).
Los cinco mejoran en los quince niveles. Se conserva el primer hueco
de F4-282 por persistencia de los tres pases. Los pisos se dan por
debajo y la media pondera por igual a los 6800 padres.

Nivel | Peor padre | Cobertura mínima (%) | Media (%) | Superan 99,99999 %
---|---:|---:|---:|---:
Binario | 65535 | 99,999952720083 | 99,999995688914 | 6340
14 tritos | 262143 | 99,999955584328 | 99,999996200176 | 6349

En el cruce aún se necesitan menos de 100 partes por mil millones.
La primera fecha del vecino en el piloto muestra por qué se puede
seguir ganando algo por el signo después de cortar el seguimiento
de la pareja. Los prefijos que resisten un plazo común del origen
siguen sujetos al [límite de F4-295](LIMITE_RELOJ.md).

### Reproducción

Desde la carpeta de fase 4, conservar `detalleCasas` en el directorio de
intercambio de [F4-307](CASAS_TRITOS.md). Se contrastan las
[huellas de resultados](evidencia/corte36/huellas.sha256) y los datos
de entrada.

```bash
bash control/comprobarLargas.sh formal
F4_LARGAS=1 bash control/comprobarLargas.sh todo 4 "$directorio"
```

La variable opcional `F4_LARGAS` conserva los archivos de intercambio.
Con `prefijos36` ya obtenido, el modo `saldo` omite la programación
dinámica desde el impar 69 y repite todo el cruce.
