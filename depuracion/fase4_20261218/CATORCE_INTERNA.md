# Leonas y Vicuñas · El trito interno y el corte en 36

[Precisión de Codex B](../../codexB/CodexBPrecision/CodexBPrecision.md) ·
[Los 6800 en 23 y 34](../../codexB/CodexBPrecision/CodexBTodos.md) ·
[Nuestro corte en 36](CORTE_DOS_PASOS.md)

Se usa \(T(x)=x/2\) para los pares y \((3x+1)/2\) para los impares,
con continuación después de 1. Para cada uno de los 6800 padres se
cuentan las clases de \(t\ge0\) en \(x=r+589824t\) módulo
\(N_b=2^{373}3^b,\ 0\le b\le14\). Una retirada garantiza para **cada**
origen un \(0<y<x\) y dos relojes finitos con \(T^jx=T^dy\).
Los relojes y el menor pueden depender de x. Una abierta carece de
certificado por esta unión.

## F4-320. El primer cruce nuevo de B

Para \(r=176379\), \(T^{16}x=12872681+43046721t\) y
\(T^9(111615+373248t)=4290893+14348907t=\lfloor T^{16}x/3\rfloor\).
Por [el signo](UN_SIGNO.md) queda la derecha o una visita directa.
[Codex B](../../codexB/CodexBPrecision/CodexB176379.md) dio la familia
y el aviso. Reproduje su prueba y volví a calcular las clases en 23
y 16. En el [cruce a 14 tritos](evidencia/catorce/cruces.csv) pasa de
100,026121941 a 99,904123154 abiertas por mil millones, redondeando.
Es el único padre nuevo por debajo de 100 en ese nivel en esta tanda.

## F4-321. Qué se aumenta

En [F4-240](TRES_ESTADOS.md) tomar
\(k=\min(14,\max(10,w-58))\) para \(w\) impares consumidos.
Las cuatro consultas a inversas mantienen sus umbrales. Sólo cambia
el tope desde el impar 72. La paridad impar regala la cifra siguiente
de \(T^{j+1}x\), el par conserva la anterior. Los tritos adicionales
son internos. Para \(p\le15\) un visitante con ventaja positiva
\(7863p>4961d\) tiene \(d\le23\). Las cuatro reglas de retirada, la
cota de ancho, las identidades de 176379 y los cuatro avisos que
usaremos después están comprobados con los módulos de B y
[Lean](evidencia/catorce/axiomas.txt). La selección de las visitas,
los vectores y las intersecciones son cálculos externos.

Rehice los dos recorridos de B. En \(u=2^j Z\) las tres elevaciones
dan el mismo sucesor en el siguiente impar a precisión constante.
Hasta allí el par conserva u. Se separan las elevaciones que puedan
cambiar una puerta antes de esa fecha. El segundo recorrido usa Z
físico y las palabras inversas. Coinciden byte a byte las filas del
peso 69, la frontera de 68 y las 137 consultas posteriores de los
padres de peso inicial menor que 16. Para los 6795 se reconstruyen
ambos cortes con [prefijos](control/prefijosCasas.py) y un
[repaso físico](control/repasarCasas.cpp). En 23 quedan 97399
prefijos y 72652 ternas de listas. La proyección a 16 y las dos
cuentas de columnas vuelven a concordar.

## F4-322. Cuánto queda al combinar los dos cambios

Para los cinco con peso 16 se rehace [F4-311](CORTE_DOS_PASOS.md)
con la fila de peso 69 de B a la precisión nueva. Dos recorridos
del vecino recuperan los mismos 433970 prefijos en 36. Devueltos
a 34 según el signo, reproducen las 112928 filas vivas de B y su
saldo total de 102000 filas al incorporar los otros padres.

Para justificar una intersección real se controla una posible
pérdida de signo. En cada prefijo de 36 los pares de cuentas
binarias sin restricción o con veto de un signo son anidados
al pasar de 13 a 14. La cantidad con los dos signos disponibles,
\(L+R-D\) en la notación de los contadores, no cambia. Es 2 en
277907 prefijos y 0 en los 156063 restantes. Por inclusión cada
continuación que permanece conserva sus opciones. Si el signo ya
se decidió entre 34 y 36, el antiguo es fijo. Las columnas en 36
sólo restringen las opciones respecto a 34, por persistencia
de los pases y el transporte de [F4-310](CORTE_DOS_PASOS.md).
Por ello las abiertas conjuntas son exactamente la intersección de
las abiertas de los dos cambios separados. Con \(a,c,p,d\) abiertas
al inicio, con el corte, con la precisión y con ambos, la retirada
común es \(a-c-p+d\). Se comprueba
[por prefijo y padre](control/cuadrarCatorce.py).

En 262143 y \(b=14\), redondeando a doce decimales por mil millones,

| Medida | Casillas por mil millones |
|---|---:|
| Pendientes de F4-307 | 444,178923425250 |
| Con el corte de F4-311 | 444,156715631150 |
| Con la precisión de B en 34 | 443,667866394941 |
| Con ambas | 443,645687039120 |
| Retirada común | 0,000028438279 |

[Solapes de los cinco](evidencia/catorce/solapes.csv) ·
[Medidas de la unión](evidencia/catorce/medidas.csv) ·
[Quince niveles](evidencia/catorce/union.csv). Todos los padres
mejoran en todos los niveles respecto de F4-307. Las coberturas se
truncan hacia abajo a doce decimales. La media da el mismo peso
a cada padre.

| Tritos de t | Primero de peor saldo | Mínima superior a | Media superior a | Superan 99,99999 % |
|---:|---:|---:|---:|---:|
| 0 | 65535 | 99,999952774483 % | 99,999995694298 % | 6340 |
| 14 | 262143 | 99,999955635431 % | 99,999996204921 % | 6350 |

En binario empatan los cuatro primeros de los cinco. Se mantiene
el [límite de los relojes acotados](LIMITE_RELOJ.md).

## Control

Con el intercambio de [F4-311](CORTE_DOS_PASOS.md), desde fase 4,
usar una ruta nueva para la salida del modo `todo`. El modo `saldo`
reutiliza las dos fronteras y los prefijos de 36 ya contrastados.
[Fuentes de B](evidencia/catorce/fuentesB.sha256) en lectura y
[huellas de la reproducción](evidencia/catorce/huellas.sha256).

```bash
bash control/comprobarCatorce.sh formal
bash control/comprobarCatorce.sh todo 4 "$directorio" "$catorce"
bash control/comprobarCatorce.sh saldo 4 "$directorio" "$catorce"
```
