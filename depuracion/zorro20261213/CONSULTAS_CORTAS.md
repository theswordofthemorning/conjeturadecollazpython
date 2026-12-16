# Ratón y Leonas con Cigarras · Tres consultas y un límite ternario

16 de diciembre de 2026 · [Consulta anterior](CONSULTA_ANTERIOR.md) · [Base](FALLO_MENOR.md) · [Lean de las tres familias](ConsultasCortas.lean) · [Lean del límite](PotenciasTres.lean)

**Para x=1944u+767 basta que R(x) alcance el corte, si los índices anteriores ya están resueltos.** La misma reducción vale para todo k≡15 módulo 27. Un primer fallo permanente también exige que 4k+1 no sea divisible por 3¹⁰.

## Una consulta

En enteros positivos se usa T(n)=n/2 si n es par y (3n+1)/2 si es impar, continuando después de 1. Escribir x=9k+2, R(x)=9x+2, y=R(x), k natural desde cero. Bien(k) es la existencia de i,j≥0 con Tⁱ(x)=Tʲ(y). La hipótesis de inducción es Bien(l) para todo l<k. El [corte](FALLO_MENOR.md#de-dónde-sale-el-doce) garantiza bajo esa hipótesis que todo z>0 con 12(z+1)≤x llega a 1.

Sea p=9l+2 con l<k. Si R(p) alcanza x, la reunión Bien(l) conecta p con x. Si además p alcanza el corte, x llega a 1. Entonces basta que y alcance el corte para obtener Bien(k). Operan tres relojes independientes, el de R(p) hasta x, el de p y el de y. En las tres filas v es el mismo entero no negativo para todos los datos.

| k | x | l | p | Pasos de R(p) a x | Imagen de p |
|---|---|---|---|---:|---|
| 27v+4 | 243v+38 | 8v+1 | 72v+11 | 3 | T³(p)=81v+13 |
| 27v+7 | 243v+65 | 16v+4 | 144v+38 | 4 | T⁴(p)=81v+22 |
| 27v+15 | 243v+137 | 4v+2 | 36v+20 | 2 | T(p)=18v+10 |

En la primera fila R(p)=648v+101 pasa por 972v+152 y 486v+76. En la segunda R(p)=8(162v+43). En la tercera R(p)=2(162v+91). Los índices son estrictamente menores incluso en v=0.

* Con v=8u+3 en la primera fila se tiene k=216u+85, x=1944u+767, p=576u+227. Tres divisiones adicionales dan T⁶(p)=81u+32 y 12(81u+33)≤x.
* Con v=8u+2 en la segunda fila se recupera [x=1944u+551](CONSULTA_ANTERIOR.md) con T⁷(p)=81u+23.
* En la tercera fila 12(18v+11)≤243v+137 para todo v.

Para los demás v de las dos primeras filas se puede continuar el reloj de p hasta verificar el corte. La tabla sola deja esa condición abierta.

## Límite ternario de un primer fallo

Tomar 4x+1=9(4k+1)=3ʷv, w≥12. Sirve cualquier factorización con v entero positivo. Poner a=2ʷv−1 y b=2^(w+1)v−1. Una racha impar de w pasos da Tʷ(a)=4x y Tʷ(b)=8x+1. Desde el primero se llega a x en dos pasos. Desde el segundo se pasa por 12x+2 y 6x+1 y se llega a y en tres.

En w=12 ya vale 96·2ʷ<3ʷ y la razón crece. Multiplicando por v se obtiene 96·2ʷv<4x+1. Por integridad 12(b+1)=24·2ʷv≤x y lo mismo vale para a. La base de 87 caminos lleva a ambos a 1 bajo la hipótesis de inducción. Por tanto un primer fallo de Bien tiene 2≤ν₃(4x+1)≤11. No se afirma que 12 sea el umbral óptimo por otros caminos.

## Alcance observado

En 2²⁰≤k<2²¹ y con los dos relojes directos hasta 20 se descuentan primero las reuniones y los dobles descensos. La familia 551 añade 494, la 767 añade 495 y la tercera fila añade 3031. Probar las dos primeras filas completas con hasta 20 pasos de p y de y añade otros 3875. La cobertura por potencias se cuenta al final del [cruce conjunto](TRIANGULO.md#cruce-sin-duplicados). El segundo sitio alto sigue pendiente fuera de las familias con otro enlace.

[Control](control_triangulo.py) · [Segunda cuenta](control_entrada_menor.py) · [Reproducción y axiomas](TRIANGULO.md#reproducción)
