import CodexBCalendarioPorCabecera

/- Codex B · R223. Recuento del conjunto completo de calendarios
   para los viajeros con dos impares al llegar a la fecha 16.
   Los enteros de la tabla codifican las fechas con bits. -/
namespace CodexBTreintaYNueveCalendarios
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBCalendarioPorCabecera (real plan exacto)
open CodexBCincoCopias (bits marca cabezas clase lista pertenece)
variable {w i j r x : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 72000

def calendarios : List ℕ :=
  [0,2,4,8,16,32,64,128,130,256,258,260,512,514,516,520,1024,1026,1028,1032,1040,
   1088,2048,2050,2052,2056,2064,2080,2112,2176,4096,4098,4100,4104,4112,4128,
   4160,4224,4352]

theorem cantidad : calendarios.length=39 ∧ calendarios.Nodup := by decide +kernel

set_option maxHeartbeats 280000000 in
theorem tabla : bits ((cabezas 0).map plan)=bits calendarios := by decide +kernel

attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes cabezas

theorem unico (p : viajero x) (e : iterar 16 x%4=3) : real x∈calendarios := by
  have b : x%65536∈cabezas (x%9) :=
    pertenece.mpr ⟨_,p,by omega,by omega⟩
  rw [←marca,lista (clase (en p)),marca] at b
  rw [exacto p e,←marca,←tabla,marca]
  exact List.mem_map.mpr ⟨_,b,rfl⟩

theorem todos (j : ℕ) :
    j∈calendarios ↔ ∃ x, viajero x ∧ iterar 16 x%4=3 ∧ real x=j := by
  constructor
  · rw [←marca,←tabla,marca,List.mem_map]
    rintro ⟨g,h,rfl⟩
    obtain ⟨r,p,_,k⟩ := pertenece.mp h
    obtain ⟨u,_,n,_,f⟩ := CodexBTreceBitsParaEntrar.ajusta r 16 2 23
    have a := f 0
    have q : viajero (r+589824*u) :=
      CodexBRedAmpliada.via (CodexBNudoDeV.dentro p u)
    have t : iterar 16 (r+589824*u)%4=3 := by
      simp only [CodexBTreceBitsParaEntrar.tramo,CodexBTreceBitsParaEntrar.sub,
        CodexBOchoPasosAlValle.inicio,mul_zero,add_zero] at a
      change iterar 16 (r+589824*u)=1024*n+31 at a
      omega
    exact ⟨_,q,t,by rw [exacto q t,show (r+589824*u)%65536=g by omega]⟩
  rintro ⟨x,q,t,rfl⟩
  exact unico q t

end CodexBTreintaYNueveCalendarios
#print axioms CodexBTreintaYNueveCalendarios.cantidad
#print axioms CodexBTreintaYNueveCalendarios.tabla
#print axioms CodexBTreintaYNueveCalendarios.unico
#print axioms CodexBTreintaYNueveCalendarios.todos
