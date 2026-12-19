import TresResultados

/- Evaluación directa con el mapa clásico del laboratorio. -/
open Desfase Encuentros

def verificarLecturas : IO Unit := do
  IO.println "x,fin_temprano,fin_tardio,desfase,ultima,uno,repite,otro,sigue,marcas,altura,pago"
  for x in [0,1,2,3,4,5,6,7,8,9,15,16,17,27,31,32,33,97,127,128,129,1023,1024,1025,212383] do
    IO.println s!"{x},{Lector.breve x},{Lector.largo x},{salida x},{tope x},{unidad x},{repitio x},{otro x},{abierto x},{(marcas x 12).card},{alto x 12},{cruce x 12 24 19 16}"

#eval verificarLecturas
