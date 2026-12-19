import Salida27
import Filas27

/-!
  Un corte exacto para la primera visita de un menor. Se distinguen
  el centro y el test de los tres sitios. No se acota el reloj externo.
-/
namespace Citas
open Salidas Reinicios Tardio27 PrecioLateral BandaImpar FechaImpar TresSitios

variable {s t n a u v k z i j m : ℕ} {f : Fila}

def Primera (p : ℕ → ℕ → Prop) (n h : ℕ) :=
  p n (iterar h n) ∧ ∀ i < h, ¬ p n (iterar i n)

theorem previo (base : iterar t n=3*a+2) (tam : 8*n≤9*a)
    (tr : Todo s a (4*u+2)) (an : ¬ Menor n (3*(4*u+2)+2)) :
    ∀ i < t+s+2, ¬ Menor n (iterar i n) := by
  have g : n≤6*u+4 := by
    have q : a+1≤4*u+2+1 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=s))
      rw [tr]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    omega
  obtain ⟨h,_⟩ := SocioTardio.cita base tr
  intro i hi e
  have b := lleva e (t+s+1-i)
  rw [← sumar,Nat.add_sub_of_le (by omega : i≤t+s+1),h] at b
  rw [show 3*(4*u+2)+2=2*(6*u+4) by omega] at an
  exact SocioTardio.mitad an (by omega) g b

theorem centro (base : iterar t n=3*a+2) (tam : 8*n≤9*a) (pos : 0<a) (mn : a<n)
    (tr : Todo s a (4*u+2)) :
    Primera Menor n (t+s+2) ↔ ¬ Menor n (3*(4*u+2)+2) := by
  obtain ⟨_,h,g,_⟩ := SocioTardio.cita base tr
  refine ⟨fun p => ?_,fun q => ⟨⟨a,s+2,pos,mn,g.trans h.symm⟩,previo base tam tr q⟩⟩
  have he := p.2 (t+s) (by omega)
  rwa [sumar,base,(BandaImpar.sigue (derecha tr)).1] at he

theorem tres (base : iterar t n=3*a+2) (tam : 8*n≤9*a) (pos : 0<a) (mn : a<n)
    (tr : Todo s a (4*u+2)) :
    Primera Abre n (t+s+2) ↔ SocioTardio.SinPar n (3*(4*u+2)+2) := by
  obtain ⟨_,h,g,_⟩ := SocioTardio.cita base tr
  refine ⟨fun p => ?_,fun q => ⟨.inl ⟨a,s+2,pos,mn,g.trans h.symm⟩,antes base tam tr q⟩⟩
  have he := p.2 (t+s) (by omega)
  rw [sumar,base,(BandaImpar.sigue (derecha tr)).1,Abre,
    show (3*(4*u+2)+2)%3=2 by omega,show (3*(4*u+2)+2)/3=4*u+2 by omega] at he
  exact ⟨fun a => he (.inl a), fun h =>
    he (.inr ⟨by decide,⟨a,s,pos,mn,(BandaImpar.sigue tr).1⟩,h⟩)⟩

/-- Adaptación de SocioTardio.uno. El silencio del centro basta. -/
theorem optimo (an : ¬ Menor n (3*(4*u+2)+2)) (tam : 8*n≤9*a)
    (tr : Todo s a (4*u+2)) (l : 2≤s) (p : 0<m) (mn : m<n)
    (eq : iterar j m=3*u+2) :
    (m=a ∧ j=s+2 ∧ peso j m=s+1) ∨ (s+2<j ∧ s+1<peso j m) := by
  have g := SocioTardio.alto tam l tr
  cases j with
  | zero => rw [iterar] at eq; omega
  | succ j =>
    rw [ultimo,T] at eq
    rw [peso_ultimo]
    split at eq
    · have b : iterar j m=6*u+4 := by omega
      rw [show 3*(4*u+2)+2=2*(6*u+4) by omega] at an
      exact False.elim (SocioTardio.mitad an (by omega) (by omega) ⟨m,j,p,mn,b⟩)
    have h : iterar j m=2*u+1 := by omega
    obtain ⟨i,hi,hf,c⟩ := OptimaSeis.mitad h mn (by omega) (by omega)
    rw [show 2*(2*u+1)=4*u+2 by omega] at hf
    by_cases w : peso i m≤s
    · have := SocioTardio.minimo (by omega) tr mn hf w
      exact Or.inl (by omega)
    have := CuatroImpares.cota_peso i m
    exact Or.inr (by omega)

set_option maxHeartbeats 1800000 in
theorem fechas_padre {r : ℕ} (hr : r ∈ QuinceMenos.pendientes) (s : ℕ) :
    ∃ b < 2^(13+s), ∃ a, ∀ v,
    let n := r+589824*(b+2^(13+s)*v)
    let m := a+3^19*2^(s+2)*v
    0<m ∧ 8*n ≤ 9*m ∧ m<n ∧
    iterar (29+s) n = iterar (s+2) m ∧ peso (29+s) n=18+s ∧ peso (s+2) m=s+1 ∧
    (Primera Menor n (29+s) ↔ ¬Menor n (iterar (27+s) n)) ∧
    (Primera Abre n (29+s) ↔ SocioTardio.SinPar n (iterar (27+s) n)) := by
  obtain ⟨g,hmem,rfl,hg,hf⟩ := Filas27.universal hr
  clear hmem hr
  obtain ⟨k,hk,hl⟩ := hf s
  have e : 2^(13+s)=2048*2^(s+2) := by
    rw [show 13+s=11+(s+2) by omega,pow_add,show (2:ℕ)^11=2048 by decide]
  have hgb : g.b<2048 := by simp only [bien,decide_eq_true_eq] at hg; exact hg.2.2.2.1
  refine ⟨g.b+2048*k,by omega,socio g k,fun v => ?_⟩
  let j := k+2^(s+2)*v
  obtain ⟨p,mn,ht,hx,hm,hw,hn,u,hu,he⟩ := hl v
  have f : g.padre+589824*(g.b+2048*k+2^(13+s)*v)=N g j := by
    unfold N j
    rw [e,mul_assoc 2048,mul_add 2048,add_assoc]
  have a : socio g k+3^19*2^(s+2)*v=socio g j := by unfold socio j; ring
  dsimp only
  rw [f,a]
  refine ⟨p,ht,mn,hm.symm,hn,hw,?_,?_⟩
  · rw [he,show 29+s=27+s+2 by omega]
    exact centro hx ht p mn hu
  · rw [he,show 29+s=27+s+2 by omega]
    exact tres hx ht p mn hu

#print axioms previo
#print axioms centro
#print axioms tres
#print axioms optimo
#print axioms fechas_padre
end Citas
