import CodexBCimasGemelas
import CodexBPasoTernario

/- Codex B · R209. Cualquier destino tiene una presentación
   por una unidad ternaria. Se puede elegir un alto con la
   parte ternaria prescrita y con ese destino a un solo puente. -/
namespace CodexBDestinosDeLosPuentes
open CodexBAntesDeDosImpares (toma sigue valor)
open CodexBVallesYAltos (Valle Alto Sube minimo)
open CodexBCancelaLaSubida (normal subiendo fija)
open CodexBInicioDeUnaSubida (Entra)
open CodexBCuatroFormulasParaTodos (uno tres exacta donde)
open CodexBDocePuentes (Puente sitio)
open CodexBIdentidadEnCuatroFilas (recupera)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b x r s t u v k m n : ℕ}
set_option maxHeartbeats 1800000

theorem unidad (p : 0<r) (h : Sube r) : valor (sigue r)%3≠0 := by
  have j := (donde p).mpr h
  have e := (exacta p).mp j
  rw [valor,ite_eq_right (by omega)]
  rcases e with ⟨_,_,f⟩|⟨_,_,f⟩ <;> omega

theorem destino (p : v=0 ∨ Valle v) : ∃ u, u%3≠0 ∧ sitio u=v := by
  rcases p with e|h
  · exact ⟨1,by decide,by rw [sitio,CodexBIdentidadEnCuatroFilas.uno,
        CodexBCancelaLaSubida.cero,e]⟩
  exact ⟨_,unidad (minimo h) h.2,by rw [sitio,recupera,←subiendo (minimo h) h.2,fija h]⟩

theorem quita (p : 0<u) (n : ℕ) : toma (2^n*u)=toma u := by
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih => rw [pow_succ',mul_assoc,CodexBCimasGemelas.doble (by positivity),ih]

theorem entrega (p : 0<u) (h : Entra k) (m : 3≤n)
    (e : 9*k=2^n*u+1 ∨ 27*k=2^n*u+1) : Alto k ∧ sigue k=toma u := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [pow_add,mul_assoc] at e
  rcases e with a|a
  · have g : k%4=1 := by omega
    refine ⟨⟨h,by unfold Sube;omega⟩,?_⟩
    obtain ⟨t,rfl⟩ := (show ∃ t, k=4*t+1 from ⟨k/4,by omega⟩)
    rw [uno,show 9*t+2=2*(2^i*u) by omega,CodexBCimasGemelas.doble (by positivity),quita p]
  have g : k%8=3 := by omega
  refine ⟨⟨h,by unfold Sube;omega⟩,?_⟩
  obtain ⟨t,rfl⟩ := (show ∃ t, k=8*t+3 from ⟨k/8,by omega⟩)
  rw [tres,show 27*t+10=2^i*u by omega,quita p]

theorem eleva (p : u%3≠0) (c : 0<k) (a H B : ℕ) :
    ∃ t n, B<t ∧ 3≤n ∧ t≡a [MOD 3^H] ∧ 3^k*t=2^n*u+1 := by
  let t₀ := a+3^H*(B+1)
  have h : B<t₀ := by
    have := Nat.le_mul_of_pos_left (B+1) (by positivity : 0<3^H)
    unfold t₀;omega
  have e : (3^k*t₀-1)%3≠0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero c.ne'
    rw [pow_succ',mul_assoc]
    have := Nat.mul_pos (by positivity : 0<3^i) (show 0<t₀ by omega)
    omega
  obtain ⟨n,v,l,f⟩ := CodexBPasoTernario.ajusta e p 3 (k+H)
  refine ⟨t₀+3^H*v,n,by omega,l,?_,?_⟩
  · unfold Nat.ModEq t₀
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  rw [mul_add,←mul_assoc,←pow_add,f,add_right_comm (3^k*t₀-1),Nat.sub_add_cancel
    (by have := Nat.mul_pos (by positivity : 0<3^k) (show 0<t₀ by omega);omega)]

theorem usa (p : 0<u) (g : Entra k) (m : 3≤n)
    (e : 9*k=2^n*u+1 ∨ 27*k=2^n*u+1) (f : normal k=r) : Puente r (sitio u) :=
  ⟨_,(entrega p g m e).1,f,by rw [(entrega p g m e).2];rfl⟩

end CodexBDestinosDeLosPuentes
#print axioms CodexBDestinosDeLosPuentes.destino
#print axioms CodexBDestinosDeLosPuentes.quita
#print axioms CodexBDestinosDeLosPuentes.entrega
#print axioms CodexBDestinosDeLosPuentes.eleva
#print axioms CodexBDestinosDeLosPuentes.usa
