# Estado de la investigación · 22 de diciembre de 2026

**[Fase 5 · Highway to Hell](fase5.md#las-tres-preguntas).** Astra espera
la indicación de Omar para arrancar. [Las V lejanas, los nueves y las capas](depuracion/fase5_20261221/UVES_Y_NUEVES.md) ·
[Árbol](MapaDeAportacionesEInvestigaciones.html) y [fuentes](MapaDeAportacionesEInvestigaciones.md).

**[Codex B, R290](codexB/CodexBFase5/CodexBNotas.md).** Para sitios
iniciales menores que \(2^w\), la [triangulación en Lean](codexB/CodexBFase5/CodexBTriangulacion.md)
reconoce las coincidencias entre posiciones 0 a \(k\) de cada rama
con \(k\ge37w\) cifras por posición. Falta detectar cuándo se han
visto todas las parejas que se reunirán. En la [muestra con \(t=0\)](codexB/CodexBFase5/evidencia/CodexBTriangulacion.txt)
de los 6800 padres, 20 cifras distinguen 146314 sitios y 19 fallan.
B estudia cómo recuperar el origen tras quitar factores de dos.

**Collatz abierta.** Los **6800 padres** siguen abiertos y en pausa
desde [F4-365 · Barrio · 2ª](depuracion/fase4_20261218/ESTADO.md).
El [respaldo](README.md#consultar-la-base) permite regenerar el catálogo.
La copia de Git LFS es del 18 de diciembre.

[Premisa](PREMISA_DE_INVESTIGACION.md) ·
[Fase 4 y niveles](FASE_4_NIVELES_DE_ABSTRACCION.md) ·
[Métodos](depuracion/fase4_20261218/METODOS.md) ·
[Tandas](depuracion/fase4_20261218/tandas.json) ·
[Complex](depuracion/mapa20261011/MapaDependenciasComplex.html#fase4)

## Qué se ha cubierto

Se usa el atajo \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares
positivos. Un socio menor de \(x>1\) es un entero \(0<y<x\) con
\(T^j x=T^\ell y\), para índices libres \(j,\ell\ge0\).
La garantía para todo \(x>1\) permitiría concluir por inducción fuerte.

| Datos adicionales del parámetro de cada padre | Cobertura mínima garantizada | Evidencia |
|---|---:|---|
| 373 bits | >99,9999509 % | [F4-162 en Lean](depuracion/fase4_20261218/PENDIENTE.md) |
| 373 bits | >99,999952893626 % | [F4-362, recibo de B](depuracion/fase4_20261218/RECIBO_16.md) |
| 373 bits y 14 cifras ternarias | >99,999955747328 % | [Balance y Lean parcial](depuracion/fase4_20261218/evidencia/recibo16/balance.csv) |

Se cuentan casillas de residuos. La garantía vale para **todos** los
miembros mayores que 1 de cada casilla cubierta. Frente a
[F4-218](depuracion/fase4_20261218/IGUALES.md) mejoran los 6800 padres.
Los peores son 65535 y 262143. Con el cruce, la media uniforme
supera el 99,999996228052 %. El 99,99999 % se supera en 6340
padres en binario y 6354 desde doce tritos. Importa el peor.

[F4-295](depuracion/fase4_20261218/LIMITE_RELOJ.md) descarta llegar
al umbral con fechas tope por casilla para el origen, aun con el
reloj del socio libre. En cada uno de los cinco padres de peso 16,
más de 100 partes por mil millones de las casillas contienen enteros
con espera arbitrariamente larga. Vale con cualquier número fijo
de tritos. La prueba usa el [recuento de Codex B](codexB/CodexBGlobal/CodexBGlobal.md),
un cruce de prefijos y la [transferencia a enteros](depuracion/fase4_20261218/RELOJ_NATURAL.md).
Ningún contraejemplo se desprende de ello.

## Cruce externo

La [segunda compilación local de Banthia](depuracion/zorro20261213/cruce20261218/CIERRE.md#segunda-pasada-local-completada)
validó los 430 módulos. Coinciden 24108 filas, sin `sorryAx` en
las 1961 consultas de axiomas.

La [cota de ciclos y su aplicación a encuentros](depuracion/fase4_20261218/CICLOS_Y_ENCUENTROS.md)
conservan hipótesis externas. Se cotejaron recibos sin repetir los cálculos de GPU.
Las [siete notas de esperas](depuracion/fase4_20261218/DOS_MARCAS.md),
los trabajos de [Winkler](depuracion/fase4_20261218/VISITAS_CRITICAS.md)
y la [pregunta de Cerdá](depuracion/fase4_20261218/RACHAS_MIXTAS.md)
quedaron contrastados en las fichas.

## Fase 4 en pausa

**Omar retiró la meta activa tras F4-365.**
Quedó pendiente garantizar el mismo origen con esperas sin tope en
la casilla, manteniendo el corte y descontando solapes.
Si se reanuda, respetar `codexB/` y leer
`~/Escritorio/omnisciencia/NOTAS.md` cada 20 tandas propias.
Última lectura tras F4-361, próxima tras F4-381.

[F4-224](depuracion/fase4_20261218/GIRO_MINIMO.md) da el menor
superviviente con signo. [F4-275](depuracion/fase4_20261218/MINIMOS_ABIERTOS.md)
da el primero sin cierre por árbol binario finito a quince precisiones.
En ambos el primer aumento común desde 373 es a 672 bits.
El crecimiento sin límite en la criba con signo equivale a Collatz.
[F4-302](depuracion/fase4_20261218/FECHA_DOBLE.md) distingue la
espera sin tope del orden máximo de su cola.
[F4-319](depuracion/fase4_20261218/PRIMER_GLOBAL.md) da el menor
entero que espera más de 389 pasos, 1200991791.
[F4-357](depuracion/fase4_20261218/INTERVALOS_GEMELOS.md)
da una condición necesaria de cambio de clase con relojes idénticos.
[F4-361](depuracion/fase4_20261218/PRIMER_PRECIO.md) recupera
la primera derrota por precio al afinar bits y tritos. Coincide
con la primera visita de un menor de 2 a 2788009000. Las posibles
diferencias tienen suma armónica finita.
En los [446 pendientes](depuracion/fase4_20261218/RECIBO_16.md)
el avance común del signo ocurre en 528 bits. Con los socios,
en 526 hasta cuatro tritos y en 520 desde cinco.

**«Modo Omniciente» en reserva.** Las
[preguntas sobre patrones](papers/fase4_20261220/PATRONES.md) esperan a que
el peor padre supere el 99,99999 % en el mismo corte.

El [borrador del producto](depuracion/fase4_20261218/PAUSA_PRODUCTO.md)
conserva la desigualdad abstracta en Lean. Falta auditar la suma por
residuos y la cola infinita. Continúa
vigente [F4-95](depuracion/fase4_20261218/PRODUCTO.md).
La [LeyDeOmar](depuracion/fase4_20261218/INVERSA.md) sigue siendo
una equivalencia. Falta la existencia de fecha para cada precisión.

El [mapa](depuracion/mapa20261011/auditoria_mapa.json) contiene 3342
afirmaciones y 698 piezas conectadas. La [prueba sin conexión](depuracion/mapa20261011/navegacion.json)
pasó en escritorio y móvil. `respuestas.db` conserva capturas literales.

[Balance histórico del 18 y sus enlaces](depuracion/zorro20261213/ESTADO_20261218.md) ·
[Fase 3](FASE_3_EL_ZORRO_DE_3_COLLATZ.md) ·
[Cruce con Banthia](depuracion/zorro20261213/cruce20261218/README.md)
