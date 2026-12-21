# Codex B · Dieciséis tritos internos a 373 bits

[Partida, F4-332](../../depuracion/fase4_20261218/RECIBO_49.md)
· [Los quince internos en 49](../CodexB49/CodexB49.md)
· [Resumen de los quince niveles](CodexBResumen16.csv)
· [Los 446 pendientes en 14](CodexBPendientes16.csv)

## Resultado

**Cotas por recuento exacto externo.** Raíz → 6800 padres
\(x=r+589824t,\ t\ge0\) → subfamilias a 373 bits y \(0\le b\le14\)
tritos de t. El mapa T divide al par por dos y lleva al impar a
\((3x+1)/2\), aun después de 1. Una casilla retirada garantiza para
cada x un entero \(0<y<x\) y dos fechas libres j y d con \(T^jx=T^dy\).
Las cotas de abiertas bajan en los 102000 pares de padre y nivel.

Tritos de t | Primer peor | Piso del peor | Piso medio | Superan el 99,99999 %
---:|---:|---:|---:|---:
0 | 65535 | 99,999952893626 % | 99,999995720547 % | 6340
9 | 262143 | 99,999955083107 % | 99,999996161284 % | 6342
10 y 11 | 262143 | 99,999955460513 % | 99,999996199599 % | 6349
12 y 13 | 262143 | 99,999955643514 % | 99,999996217821 % | 6354
14 | 262143 | **99,999955747328 %** | 99,999996228052 % | **6354**

Pisos truncados, media con el mismo peso para cada padre.
[Enteros de la unión](CodexBUnion16.csv). Los
[cinco cruces](CodexBCruces16.csv) adelantan el paso de 372583 a
nueve tritos y el de 280347 y 503655 a diez y once. En catorce siguen
446 por encima de 100 abiertas por mil millones, en 92 cabeceras.
Por peso de la cabecera son 371 de peso 14, 70 de peso 15 y cinco
de peso 16. [Los 21 con menos de 120](CodexBCercanos16.csv) empiezan
en 476955 con 114,398548144387. [Comprobaciones](CodexBRevision16.txt).

Padre | Anterior a 14 | Actual a 14 | Ganancia
---:|---:|---:|---:
65535 | 379,433309660 | 379,085922049 | 0,347387611
262143 | 442,932223433 | 442,526719258 | 0,405504175
327679 | 440,986337089 | 440,582697901 | 0,403639188
458751 | 442,147223627 | 441,742439750 | 0,404783878
524287 | 373,598361295 | 373,256325163 | 0,342036132

Partes por mil millones del padre redondeadas por separado.
[Los 75 enteros](CodexBSaldo16.csv) · [doce decimales](CodexBResultado16.txt).
La mejora del peor deja 342,526719258 por mil millones sobre la meta.
La barrera de [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
sigue en pie. Para cruzarla hará falta cubrir enteros cuyos relojes
del origen pueden crecer sin cota en la misma casilla.

## Justificación de las cotas

**Prueba escrita.** Partiendo de la fecha 16, el prefijo determina
\(Z=T^jx\bmod 3^{w_j}\) al llevar \(w_j\) impares. Para calcular
[las cuatro pruebas](../CodexBPrecision/CodexBPrecision.md#2-qué-cambia-y-hasta-dónde-llega-la-prueba-en-lean)
se toman \(k=\min(16,w_j)\) tritos internos. Los dos destinos que
multiplican por tres admiten \(k+1\). Una ganancia estrictamente
positiva con \(p\le17\) impares inversos tiene \(4961d<7863p\),
luego \(d\le26\). [Los lemas de precio en Lean](../CodexBPrecision/CodexBPrecision.lean)
sirven hasta 40 y dan saturación desde peso 256 para \(p\le21\).
Se conserva el tratamiento de x pequeño de F4-240 y las ocho
prolongaciones de 389 a 392. Las cifras de t siguen siendo b.

Para ahorrar memoria, al primer peso por encima de
\(\lfloor4961j/7863\rfloor+36\) o de 255 se conserva el veto del
primer signo y se dejan pasar las demás pruebas posteriores. La salida
es necesariamente impar, con imagen 2 módulo 3. Si quedan n lecturas
hasta 389, se deja \(D=2^n\), \(L=R=1+2^{n-1}\) para \(n>0\)
y \(D=L=R=1\) para \(n=0\). En el primer caso quedan dos palabras
sin signo decidido, en el segundo una. El [coste de la franja](CodexBAltura.md)
antes de saturar es inferior a 0,000004377 por mil millones, ya incluido
en las cotas. El [lema en Lean](CodexBAltura.lean) acota palabras.
La aplicación a esta cuenta y la ejecución de los programas son externas.

Se guarda \(L,R,e=L+R-D\) como en
[F4-324](../../depuracion/fase4_20261218/INICIO_INTERIOR.md), con \(0\le e\le2\).
La [primera vía](CodexBFranja.cpp) usa \(2^j Z\), bloques de 64 bits,
la [adaptación a 16](CodexBAdaptar16.py) y una base de 14 tritos.
El paso par conserva esa coordenada. Dos impares anulan la diferencia
entre elevaciones. Se marcan diferencias de umbrales y preimágenes
por un impar como [en quince](../CodexBQuince/CodexBQuince.md).
La [segunda vía](CodexBFisica16.cpp) usa Z, palabras inversas y
bloques de 32 bits. Detecta las repeticiones de las cuentas.

## Dos comparaciones

* En 49 se [decodifican](CodexBLecturas16.h) las dos tablas y se
  [comparan](CodexBCotejo16.cpp) los 19 pesos de 31 a 49 en cada uno
  de los \(2\cdot3^{15}\) restos no divisibles por tres. Coinciden
  [los 545258466 triples](CodexBCotejo16.txt). Para los 6795 padres
  de peso menor que 16 coinciden también las 278507 consultas de la
  lectura en 23. Se repasan 97344 prefijos de siete bits de t y
  cinco descuentos parciales. Se mantienen las columnas y los descuentos
  hasta 49 del [método anterior](../CodexBPlena/CodexBPlena.md).
  [Resumen antes de cambiar los cinco de peso 16](CodexBMedidas16.csv).
* En los cinco restantes se usan [las columnas de 36](../../depuracion/fase4_20261218/CORTE_DOS_PASOS.md),
  a 20 bits de t. Se omiten los prefijos ya nulos. Se dividen los demás
  en 8192 piezas hasta 33 bits. La [primera modalidad](CodexBCruce16.cpp)
  sigue los bits y las tablas de ganancias. La segunda sigue las paridades
  y las palabras inversas. De 2648352386 hojas que llegan al cruce,
  75917924 ya se unieron con el vecino y 806739478 siguen dentro de
  su autómata. Fuera basta la cota de 16. Si sigue dentro se toma el
  mínimo con la lectura del vecino de F4-332, conservando el veto.
  El [mínimo por signo](../CodexBIntermedia/CodexBInterseccion.lean)
  se aplica si falta decidirlo. Si ya se decidió sólo se usa el mínimo
  de totales para ese signo.

Una modalidad suma lo que queda y la otra resta lo que se pierde.
Las dos comparten datos previos, la regla de cruce y parte del código.
Los 433970 triples de prefijos coinciden byte a byte. En 432601 baja
la cota total y en 185 el saldo es cero. Al tomar también el mínimo
con la tabla de quince en 36 se recuperan los mismos triples de 16.
Las columnas se aplican por firma y por prefijo. El
[control final](CodexBResumen16.py) compara con la unión anterior,
comprueba que la elevación a un trito más nunca empeora la cota
y vuelve a calcular los porcentajes, los cruces y los pendientes.
No se suman otros avisos que puedan tocar las mismas casillas.

## Repetición en el HP

El [recibo ligero](CodexBRecibo16.py) verifica diez huellas, los
75 cambios, las desigualdades de cruce y la coherencia del resumen.
Para rehacer los 102000 pares se usan los directorios locales previos
del [cálculo de 49](../CodexB49/CodexBRepetir49.sh). El noveno argumento
opcional del [script](CodexBRepetir16.sh) indica un cálculo de 16 ya
hecho para reutilizar sus dos tablas de 49, consultas, prefijos y
control de 68. [Huellas de control](CodexBHuellas16.txt). Las tablas
voluminosas permanecen en el HP. Las posiciones de la tabla física
pueden depender del reparto de hilos, por eso se coteja cada valor
decodificado.

```bash
c="$lab/codexB/CodexBDieciseis"
python3 -I -B "$c/CodexBRecibo16.py"
bash "$c/CodexBRepetir16.sh" "$lab" "$w/vecino" "$w/todos" "$w/quince" \
    "$w/treintayseis" "$w/intermedia" "$w/escalon" "$w/dieciseis"
```
