import CodexBProyeccionBinaria

/- Codex B · El estado en el paso 16 determina los bits de la
   llegada corta. La clase módulo nueve de esa llegada se puede
   cambiar conservando el resto binario y el peso. -/
namespace CodexBTransportaCatorce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBCuentaCatorce
open CodexBCorteCatorce (Envia)
open CodexBNudoDeV (En origen)
open CodexBDosExcepciones CodexBProyeccionBinaria
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u i x y z w b : ℕ}

theorem residuo (p : En r x) (g : Envia r i) :
    iterar 14 x%108=CodexBCorteCatorce.marca i := by
  have h : x=r+2^14*(36*(x/589824)) := by have := origen p;rw [P] at this;omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 1≤peso 14 r by have := g.1;omega)
  rw [h,(alzar _ _ _).1,e,pow_add,show 3^1*3^k*(36*(x/589824))=108*(3^k*(x/589824)) by ring,
    Nat.add_mul_mod_self_left,g.2]

theorem dos (m : iterar 14 x=V y) (h : y%4=3) : 4*iterar 16 x=9*y+5 := by
  have e : T (V y)=T y := by
    rw [T,T,V,ite_eq_left (by omega),ite_eq_right (by omega)]
  have j := CodexBDosLecturas.dos_pasos h
  rw [V] at j
  rw [show 16=14+2 by decide,Salidas.sumar,m,iterar,e]
  rw [show 2=1+1 by decide,iterar] at j
  omega

theorem destino (p : En r x) (g : emite r) :
    ∃ y, iterar 14 x=V y ∧ y%4=3 ∧ CodexBCincoCopias.Valida (y%9) ∧ 4*iterar 16 x=9*y+5 := by
  obtain ⟨a,h,i⟩ := clase.mp g
  have v := residuo p i
  let y := (iterar 14 x-1)/3
  have u : iterar 14 x=V y ∧ y%4=3 ∧ CodexBCincoCopias.Valida (y%9) := by
    unfold y V CodexBCincoCopias.Valida
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [CodexBCorteCatorce.marca] at v <;> omega
  exact ⟨y,u.1,u.2.1,u.2.2,dos u.1 u.2.1⟩

theorem emisor (g : Cita r t 14 x z) : emite r := by
  have e := CodexBRestosDeEntrada.sube g.1.1 (CodexBIntermedioNecesario.necesario g)
  rw [fuente,List.mem_filter,decide_eq_true_eq] at e
  exact e.2

theorem transfiere (p : Cita r t 14 x z) (q : En s y) (h : emite s)
    (f : iterar 16 x ≡ iterar 16 y [MOD 2^(14+b)]) :
    ∃ w, Cita s (w%589824) 14 y w ∧ z ≡ w [MOD 2^(16+b)] := by
  obtain ⟨w,i,_,v,g⟩ := destino q h
  have a := dos p.2.2 (CodexBNudoDeV.cuatro p.2.1)
  have e := f.mul_left' 4
  rw [a,g,show 4*2^(14+b)=2^(16+b) by rw [show 16+b=2+(14+b) by omega,pow_add 2 2];rfl] at e
  have d : z ≡ w [MOD 2^(16+b)] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 9))
      (e.add_right_cancel' 5)
  have w0 := CodexBCincoCopias.cambia p.2.1 (esquina d).1 v
  exact ⟨w,⟨q,w0,i⟩,d⟩

end CodexBTransportaCatorce
#print axioms CodexBTransportaCatorce.dos
#print axioms CodexBTransportaCatorce.destino
#print axioms CodexBTransportaCatorce.transfiere
