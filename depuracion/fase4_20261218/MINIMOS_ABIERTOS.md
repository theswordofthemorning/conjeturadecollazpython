# Leonas y Perdices · El primer parámetro sin cierre finito

[Criba con signo](GIRO_MINIMO.md) · [Cierre en tres filas](FIN_DE_RACHA.md) ·
[Ventana de todas las bandas](SALIDA_BANDAS.md) · [Tabla por padre](evidencia/siguientes/primeros.csv)

Para \(x=P_r(t)=r+589824t,\ t\ge0\), usar \(T(x)=x/2\) si es par
y \((3x+1)/2\) si es impar. Continuar tras 1. Escribir
\(Z=T^j x\) y \(w=w_j(x)\) para el peso, cantidad de impares
en los sitios 0 a \(j-1\). Se usan los mismos 6800 padres.

## F4-272. Qué se busca después del mínimo con signo

A fecha \(j=16+K\) y precisión \(u=2+b,\ 0\le b\le14\), la casilla
tiene paso \(2^j3^u\) en el origen. El cierre es el de F4-256.
En cada una de las filas \((V,v)\) dadas por
\[
 D=(Z,w),\qquad L=(\lfloor Z/3\rfloor,w-1),\qquad
 R=(3Z+(Z\bmod3),w+1)
\]
se permite cualquier \(d,y\ge0\) con \(T^d y=V,\ p=w_d(y)\le v+u,\)
\(2^d3^v\le2^j3^p\). En igualdad se exige \(y<x\). Una hoja
se cierra con \(D\) o con los dos auxiliares. La casilla se cierra
si admite algún árbol binario **finito** de paridades adicionales
con todas sus hojas cerradas, manteniendo \(u\).

Sea \(m^*_{r,b}(K)\) el menor \(t\) cuya casilla no se cierra así.
Siempre existe. En la columna ternaria del [representante de
F4-118](REPRESENTANTES.md), las bandas están libres en 16. Elegir
todos los bits adicionales impares mantiene esa propiedad por
[F4-261](CEROS_AISLADOS.md). Se puede realizar cada longitud finita.
Que una casilla quede abierta no da un natural sin socio menor.

En \(K=373\), partir del [primer signo admisible](evidencia/minimos373.csv).
Según [F4-258](evidencia/racha/perfilRacha.csv), en 1374 padres hace
falta otro candidato para el nivel 14. En la primera ronda, de
los 1374 sucesores con signo quedan 361 que también se cierran a
ese nivel. Se reutilizan las once listas de giros en todas las rondas.

## F4-273. Por qué basta el sucesor y cómo decidirlo

El [módulo de Lean](lean/MinimoAbierto.lean) usa un nodo
\((j,w,x,Z)\). La traslación en la columna, de índice \(q\), suma
\(2^j3^u q\) a \(x\) y \(3^{w+u}q\) a \(Z\). Un cierre local
se conserva al trasladar y al leer cualquier bit. Por tanto
existe un árbol finito de cierre si y sólo si existe una profundidad
común tal que se cierran todos los trasladados tras esa cantidad
de pasos. Cada palabra finita de paridades corresponde a una
clase binaria del índice.

* `divide` separa los índices \(q=e+2a,\ e=0,1\). Los hijos son
  el siguiente nodo de los trasladados de índices 0 y 1, en algún
  orden de paridad. Si ambos se cierran, tomar la mayor profundidad
  de los dos. `posterior` y `afina` dan la persistencia al aumentar
  por separado el corte y los tritos.
* `abierto` descarta todo cierre finito si \(2^j<3^w\) y no hay
  pase a ninguna banda \(I_h=[3^h(Z+1)-2^h,3^h(Z+1))\) de peso
  efectivo \(w+h\). Dada una profundidad \(n\), se resuelve
  \(Z+3^{w+u}q+1\equiv0\bmod2^n\). Tras los \(n\) unos todas las
  bandas continúan libres, en particular faltan \(D\) y \(R\).
* `rechazo` prueba que hasta fecha 688 un fallo de la criba con
  signo da cierre. Si falla el peso, el propio destino tiene
  pase directo con reloj cero. Cuando la criba exige un signo,
  \(3^{w-1}<2^j\) ya da pase a \(L\). En resto 2 se transmite
  al siguiente \(L\). Si se consume con bit cero en resto 1
  se convierte en \(D\). La comparación de potencias que basta
  para esta implicación se decide en el núcleo hasta 688.

Así \(m_r(K)\le m^*_{r,b}(K)\) en ese rango. Para cada nuevo
candidato se acota el primer nivel de cierre finito, con 15 como
centinela de ausencia hasta 14. En un nodo se obtiene una cota
inferior \(g\) por el primer nivel con pase a alguna banda y una
superior \(c\) por el primer cierre local. Si ya cayó la pendiente,
\(g=c=0\). Si los hijos dan \([a_0,b_0],[a_1,b_1]\), se usa
\[
 [\max(g,a_0,a_1),\ \min(c,\max(b_0,b_1))].
\]
Se puede construir cada nodo de paridades a \(u=16\) y leer en él
todos los niveles. La palabra prescribe la misma rama a precisión
menor, pues el representante pertenece también a ella. La
invariancia de los pases permite cualquier representante. Sólo se
expande si la raíz sigue sin decidirse. Un límite de ejecución que
se agotase sin igualdad de las cotas causaría error.

## F4-274. Resultado de las dos cuentas

En las nueve rondas se examinaron 1374, 361, 111, 34, 9, 6, 4, 3 y
2 sucesores. Llegan a la novena **360447** y **571483**.
Son 1904 sucesores y [1910 nodos](evidencia/siguientes/arboles.csv).
De las 530 raíces cerradas a nivel 14, 527 dan \(D\) y tres
dan \(L,R\) en 41407, 140103 y 402075. Sólo dos raíces requieren
ramificar para decidir su nivel. En 66463 la palabra adicional
`10` deja las bandas libres y en 281023 basta `0`. El índice del nodo
en la tabla es un uno seguido de la palabra en binario. Una
terna `-1,-1,0` también puede indicar una prueba omitida por
haberse igualado ya las cotas.

Nivel | Mínimos que suben frente al signo | Mayor mínimo | Padre | Suma de los 6800 mínimos
---:|---:|---:|---:|---:
0 | 658 | 919960832 | 19567 | 438052115428
14 | 1374 | 1400105890 | 496455 | 494651657485

El menor sigue siendo 2036 en 110127. En [los quince
niveles](evidencia/siguientes/resumen.csv) hay 7644 pares distintos
de padre y mínimo, de los cuales [1502 son nuevos](evidencia/siguientes/nuevos.csv).
Aparecen 102000 entradas contando todas las repeticiones.

1. [Sucesor por giro](control/siguienteGiro.cpp) y
   [control de los intervalos](control/contrastarSiguiente.cpp)
   aplican las dos estrategias de F4-224. Los nuevos intervalos
   entre el primer y el último candidato por padre suman
   96977743777 unidades de \(t\), además de las de F4-224.
2. [El generador](control/siguientes.py) usa la ventana transportada
   de todas las bandas y la del visitante corto. [El contraste](control/validarSiguientes.py)
   vuelve a calcular los nodos por pasos, decide las bandas por
   separación de potencias y cada fila por relojes, y toma el mínimo
   por nivel sobre los candidatos en lugar de completar la lista
   por orden de aparición. Rigen los márgenes de F4-258 y F4-271.
   Ninguna cuenta de cobertura se incrementa por clasificar un mínimo.

## F4-275. Primer plazo común para los 102000 casos

**672 es el primer \(K\ge373\) con todos los mínimos estrictamente
mayores que en 373. Vale también para cada nivel por separado.**
Los [plazos](evidencia/siguientes/plazos.csv) incluyen los 8704
candidatos, con `desde=hasta=-1` si no dan un mínimo. Cada mínimo
usado en 373 ha tenido un rechazo con signo a más tardar en 688.
Por F4-273 queda cerrado en esa fecha. Ningún parámetro menor
puede reabrirse.

Para el sentido contrario, en los quince niveles sigue apareciendo
\(r=287983,\ t=22345527,\ x=13179928405231\). A fecha 687,
\(w=434,\ Z=24150747554578\). Las dos ventanas coinciden en que
**todas las bandas siguen libres incluso con \(u=16\)**. En la
segunda ventana el control de separación se extiende a
\(d<1024\), pues \(2(w+u)=900\). Así el parámetro continúa abierto
hasta 687. A fecha 688 cae a 12075373777289. Restar 16 da el corte.

El [control formal](control/formalSiguientes.py) utiliza los 6800
plazos de [F4-224](GIRO_MINIMO.md) ya comprobados y genera 31 grupos
adicionales para los 1502 nuevos. En cada grupo se verifican en el
núcleo el primer rechazo con signo, el primer descenso y las
progresiones de la garantía de `GiroMinimo`. Véanse [axiomas y
reproducción](evidencia/siguientes/axiomas.txt). La elección de los
mínimos, las ausencias de banda en los datos y el ensamblaje del
plazo común dependen de los cálculos externos y del argumento escrito.
El plazo es un diagnóstico del crecimiento. El corte de cobertura
se mantiene en 373.

```bash
bash control/comprobarSiguientes.sh datos 3
bash control/comprobarSiguientes.sh formal 2
```
