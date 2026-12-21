# Vicuñas y Leonas · El primer parámetro que falta en la unión

[Sucesores](MINIMOS_ABIERTOS.md) · [Unión anterior](PESO_VECINO.md) ·
[Nuevo saldo](evidencia/nuevas/union.csv)

Se conserva \(T(x)=x/2\) si es par y \((3x+1)/2\) si es impar,
sin parar en 1. Con \(P_r(t)=r+589824t,\ t\ge0\), una casilla fija
los 373 bits de \(t\) y \(b=0,\ldots,14\) tritos. Todo \(x>1\)
de una casilla cubierta debe tener un socio \(0<y<x\) tal que
\(T^j x=T^d y\) con \(j,d\) libres. En esta ficha se cierra la
diferencia entre el primer parámetro fuera de la unión efectiva
y el primero que resiste [los tres pases](FIN_DE_RACHA.md).

## F4-279. Del candidato al prefijo

Entre los 1904 sucesores de F4-274, 530 quedan cubiertos al menos
al último nivel. En cada uno se mira el **primer nivel que lo
cierra**. En las 527 visitas directas se retira el sufijo común
de las rutas. Para los relojes reducidos \(j,d\), con pesos
\(w,p\), poner
\[
 a=2^{(16-j)_+}3^{(p-w)_+},\qquad h=2^{(16-j)_+}3^{(w-p)_+}.
\]
Reducir el origen módulo \(2^j a\) y restar al visitante el mismo
número de pasos \(2^d h\). Así se obtiene una pareja \(u,v\).
Los tres casos de dos auxiliares se guardan en 389.

La [preparación](control/familiasNuevas.py) aparta 261 directas de
fecha a lo sumo 16, 175 con prefijo ya rechazado internamente,
una incluida en las parejas de 34 y tres de 360447 con \(j=17\)
que requieren tritos. Es una partición según el orden de los filtros,
distinta de la de F4-281. En todos los casos apartados se comprueba
aparte que el candidato ya estaba cubierto en su primer nivel.
Quedan 87 directas de \(j>16,\ a=1\) y las tres dobles. Estas
[90 familias](evidencia/nuevas/familias.csv) son disjuntas incluso
al ignorar los tritos y en cada una el signo pedido desde 16
ya está decidido en su prefijo.

## F4-280. Orden y elevación de todas las visitas

Para cada una de las [527 directas](evidencia/nuevas/directas.csv)
se verifica
\[
 0<v<u,\quad T^j u=T^d v,\quad 3^w a=3^p h,\quad 2^d h\le2^j a .
\]
[El criterio de F4-228](lean/AvisoPrevio.lean) da la visita de
\(v+2^d h q\) para \(u+2^j a q\) con todo \(q\ge0\). El origen
de la casilla está en esa progresión y el paso de la casilla es
múltiplo del paso de la progresión.

Para las tres dobles, el [criterio de F4-259](lean/DosCierres.lean)
prueba socio en toda la progresión de paso \(2^{389}\) por medio
de dos visitantes distintos. Basta uno según el primer signo en
resto 1 después de 389, incluida esa fecha. Las comprobaciones
individuales las genera [este control](control/formalNuevas.py).
[Reproducción y axiomas](evidencia/nuevas/axiomas.txt). Se incluye
la verificación de los casos que no mejoran el porcentaje.

## F4-281. Retirada neta

La [clasificación puntual](evidencia/nuevas/orden.csv) usa el siguiente
orden sobre los 530 sucesores con cierre.

Grupo | Motivo | Cantidad
---:|---|---:
1 | Familias de F4-229 y F4-252 | 3
2 | Pareja de 34 | 6
3 | Columna de 16 para su signo | 357
4 | Sin posibilidad en los ocho finales de F4-241 | 127
0 | Queda alguna posibilidad en la unión anterior | 37

El nivel 15 en `columna` significa ausencia hasta 14. La máscara
vale \(-1\) si el grupo ya se decidió antes de revisar los finales.
Ninguno de los 530 pertenece al grupo de peso inicial 16 ni a los
dos prefijos adicionales de F4-259. Los 37 son binarios y están
entre las 90 familias. Se contrastan [los niveles puntuales](control/ordenNuevas.py)
por [ambos recorridos ternarios](control/columnasNuevas.cpp).
La máscara de finales se vuelve a leer por inversión bit a bit.

Para cada una de las 90 familias se mide la cantidad de
continuaciones binarias de F4-241 y se restan las parejas anteriores
contenidas en ella. Entre las cinco directas de fecha menor que 34,
sólo 487423 requiere tal resta. Los [768 prefijos](evidencia/nuevas/exclusiones.csv)
que contiene agotan exactamente su cuenta. Las otras fechas no
tienen parejas pendientes de descontar. De las 90 quedan 37 con
saldo binario positivo, incluida la doble de 140103.

Sea \(s\) el signo ya consumido. Para cada uno de los cinco padres
que comparten los 16 bits de entrada, se cuentan las columnas sin
visita directa en 16 ni visita al lado \(s\). En 301851, 373407 y
435103 hay que retirar además una columna entera en el nivel 14
si todavía aparece en esa cuenta. Ésas son todas las intersecciones
con las familias previas que quedan en estos prefijos. El
[producto de los saldos](control/saldoNuevas.py) y
[la resta por complementos](control/contrasteNuevas.py)
coinciden en [6750 entradas](evidencia/nuevas/saldo.csv).
Las [857 consultas](evidencia/nuevas/respuestas) son 784 de fecha
hasta 68 y 73 posteriores. En 389 se pueden resolver directamente
con [las ocho prolongaciones](control/consultaFinal.cpp).

Mejoran **165 padres en cada nivel**. La mayor contribución es
la de 12135 con \(j=27,\ d=19\). Los mismos 6340 y 6349 padres
superan el 99,99999 % a 0 y 14 tritos respectivamente. Siguen
los pisos de [F4-278](PESO_VECINO.md), superiores a
99,999952719724 % y 99,999955582107 %. La media uniforme sobre
6800 supera 99,999995688236 % y 99,999996197670 %.

## F4-282. Coinciden los dos mínimos

Para cada uno de los 102000 pares de padre y nivel, el primer
parámetro fuera de la unión de F4-281 es exactamente
\(m^*_{r,b}(373)\) de [F4-274](MINIMOS_ABIERTOS.md).

**Hasta el mínimo.** El rechazo de signo se usa ya en F4-241.
Para todos los \(t\) anteriores al mínimo que sí pasan el signo
se ha de contar una de estas posibilidades.

* El primer parámetro con signo de F4-224 estaba cerrado al nivel
  examinado. [F4-259](FIN_DE_RACHA.md) acreditó la inclusión de
  cada uno desde su primer nivel de cierre.
* Es uno de los sucesores de F4-274, por la comprobación de los
  intervalos. Si está antes del mínimo, pertenece a los 530 del
  cuadro anterior y su nivel de cierre es a lo sumo \(b\). La
  unión anterior y los descuentos de F4-281 lo incluyen desde
  ese primer nivel. La inclusión persiste al afinar los tritos.

**En el mínimo.** Basta ver que toda retirada de la unión implica
cierre finito a su precisión. Las visitas directas elevables cumplen
el precio de F4-256. Una igualdad a reloj fijo bajo todos los
traslados del mismo paso binario, con el visitante de la forma
\(x-c\), obliga a igualdad de pesos al comparar las pendientes.
Eso incluye las parejas a igual peso, los retornos y el vecino.
Los pases en 16 o 34 tienen el presupuesto correspondiente de
impares. Los dos cierres de F4-259 y los de F4-280 tienen certificado
explícito. Los avisos previos a 16 de [F4-228](AVISO_PREVIO.md)
son pases a \(L\) tras un impar. Sus dos condiciones de pendiente
dan \(3^w\le2^{j+1}\) y \(2\cdot3^w\le3\cdot2^{j+1}\) para
los visitantes de reloj cero y uno. En igualdad conservan la
comparación estricta con el representante. El aviso se transmite
hasta consumir el signo.

Finalmente, en [F4-240](TRES_ESTADOS.md), las ventajas estrictas
de las cuatro pruebas implican la desigualdad de pendientes por
la comparación de potencias allí demostrada. El presupuesto
\(k\le\max(10,w-58)\), con \(w\ge11\), basta para la elevación
en las cuatro filas, incluyendo el trito extra al leer un impar.
La primera da \(D\). Las otras tres tras un impar dan respectivamente
\(D,L,R\) en el siguiente sitio. En efecto, los destinos se
actualizan como
\[
 T(3Z+1)=TZ,\qquad (Z-1)/2=L(TZ),\qquad T(3Z+2)=R(TZ).
\]
Los avisos son pases pendientes. Un signo prohibido consumido
da \(D\), los dos avisos simultáneos dan \(L,R\). Si se retira
por todas las continuaciones a 392, se tiene el árbol finito de
tres bits. El mínimo de F4-274 carece de todo cierre finito de
este tipo y por eso falta en la unión.

La igualdad de mínimos no identifica las dos coberturas en todos
los demás parámetros. Tampoco excluye que los representantes
abiertos tengan socio. El argumento es escrito con recuentos
externos y los criterios parciales certificados en Lean.

## Verificación

Partir del directorio de intercambio de [F4-278](PESO_VECINO.md)
con `F4_PESO=1`. [El control](control/comprobarNuevas.sh) verifica
las huellas. `saldo` permite reutilizar las respuestas de fechas
posteriores a 68 y vuelve a comprobar las de 389.

```bash
bash control/comprobarNuevas.sh formal
bash control/comprobarNuevas.sh todo 4 "$d/corte"
bash control/comprobarNuevas.sh saldo 3 "$d/corte"
```
