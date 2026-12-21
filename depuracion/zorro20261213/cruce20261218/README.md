# Ratón y Leonas · Cruce con Banthia

**[Verificación terminada el 19 de diciembre](CIERRE.md)** · [Informe de axiomas](evidencia/axiomas.txt) · [Fase 4](../../../FASE_4_NIVELES_DE_ABSTRACCION.md)

[Salón de Omar, dos recorridos interactivos](SALON.html) · [Controles](CONTROL.md) · [Tandas del Zorro](../TANDAS.md) · [Fase 3](../../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md)

**Balance.** El laboratorio supera el 99,9 % con su propio criterio
de reunión con un menor, incluso dentro de cada padre por separado.
**Siguen abiertos los 6800 padres.** Un solo positivo sin socio menor
impediría retirar el suyo. Tampoco se ha demostrado que todo positivo
llegue a 1.

Un padre es la progresión \(r+589824t\) con \(t=0,1,\ldots\) y
\(r\) en [la lista histórica](../padres_tres_20261215.txt).
Dos positivos se reúnen si pisan el mismo entero en dos instantes
posiblemente distintos. Es la uve de Omar. Un socio de \(x\) debe ser
positivo y menor que \(x\). En el mapa clásico C se divide el par por
dos y se toma \(3x+1\) en el impar. En un paso impar T toma \((3x+1)/2\).
En los pares coincide con C. S lleva de impar a impar. Los tres
relojes siguen después de visitar 1.

## Cuatro preguntas que hay que mantener separadas

| Pregunta | Resultado | Qué se ha contado |
| --- | --- | --- |
| ¿Se reúne cada miembro de una subfamilia con algún menor? | [Casillas completas, Lean](SUBFAMILIAS.md). Globalmente al menos 99,9030125 % con 35 bits extra. Dentro de cada padre más de 99,9 % con 195 bits. | Progresiones enteras al fijar bits bajos de \(t\). El porcentaje global incluye lo que ya cubría Ratón. |
| ¿Cuánto añaden los visitantes laterales al descontar las coincidencias? | [Cuenta entera](LATERALES.md). En el corte 46 la cobertura global alcanza 99,9082140 %. A 8192 queda una fracción global de aproximadamente \(1,33\cdot10^{-129}\). | Densidad de orígenes con socio menor. El corte limita la información usada en la prueba. |
| ¿Quién visita \([1,2^{565})\)? | [Visitas, Lean](VISITAS.md). Banthia supera 99,901 %. El ajuste de tres capas y reflexión supera 99,9429002 %. | Densidad natural en cada progresión fija. La altura puede ser mucho mayor que 1. |
| ¿Quién llega a 1 dentro de dos plazos logarítmicos? | [Cuenta de llegada](CUENTA.md) y [traslado a cada padre](DIRECTA.md). En la banda de impares el exponente del denominador pasa de 414806 a 405924. | Cota inferior de recuento en una banda y luego en los índices de cada progresión. Su alcance formal consta en la ficha de la cuenta. |

La [lectura de las dos pruebas](LECTURA.md) explica el 98,8471137 %
original, de qué parte del método de Banthia se puede hacer uso y por
qué no se pueden sumar estas filas. [Códigos](CODIGOS.md) y
[Fechas](FECHAS.md) muestran lo que se conserva al cambiar de padre,
de lado y de instante sin perder el parámetro común.

## Dónde mirar para retirar un padre

1. [La ley de los mínimos](LEY.md) asigna cada clase a su menor
   positivo. [Velocidad](VELOCIDAD.md) estudia cuándo la respuesta de
   una búsqueda finita acierta ese mínimo. [Progresiones](PROGRESIONES.md)
   distingue un módulo fijo de uno que crece con la muestra.
2. [Futuro](FUTURO.md) y [Desfase](DESFASE.md) separan repetición y
   fuga. [Tronco](TRONCO.md) cambia el destino de la cuenta inversa.
   [Retiro finito](RETIRO_FINITO.md) y [Cuatro quintos](CUATRO_QUINTOS.md)
   precisan qué dato descartaría mínimos hasta una cota dada.
3. [Una fila](FRONTERA.md) y [muestras por bloques](MUESTRAS.md)
   detectan los desacuerdos que produciría una clase ajena. En los
   [dos relojes](LIBRES.md) se distingue una coincidencia puntual de
   una identidad que sirve para toda la familia.
4. [Parejas](PAREJAS.md) y [ternas](TERNAS.md) tienen esperas medias
   distintas en el lector binario. [Listas](LISTAS.md) y
   [bloques](BLOQUES.md) localizan la primera discrepancia. En
   [la última capa](CAPAS_ALTAS.md) queda un criterio equivalente al
   retiro. Falta probar que los desacuerdos **permanentes** tienen
   suma de recíprocos finita.

## Qué ve el cantinero

En [el salón](SALON.md), A y B bajan bajo sus orígenes en los pasos
1 y 21 de T. Se reúnen en 8 en los pasos 39 710 y 39 304. Llegan a 1
tres pasos después. [La vista interactiva](SALON.html) reconstruye
este ejemplo concreto. Se puede comparar el mismo instante de los dos
recorridos o mirar el encuentro a dos horas distintas.

[Después del primer corte](SALON_LARGO.md) se miden las imitaciones de
los tres ciclos negativos hasta la primera bajada bajo
\(\lfloor\log_2 x\rfloor^{30}\). De 37 897 y 37 462 pasos, las copias
de longitud al menos doce cubren 871 y 943 posiciones distintas.
El [control del ritmo](RITMO.md) y su extensión a las imitaciones dan
cotas por ventanas salvo un conjunto de orígenes de suma de recíprocos
finita. Ninguna de esas cotas por separado fuerza que los dos destinos
coincidan.

Las fuentes externas se fijan por [revisión y huellas](banthia/fuentes.sha256).
Se conservan [autoría y procedencia](banthia/NOTICE) y
[licencia](banthia/LICENSE). Los ficheros del laboratorio y las
instrucciones de reproducción están enlazados en [Control](CONTROL.md).
