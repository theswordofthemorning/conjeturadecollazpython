/- Identificación de los testigos de salida con las preguntas de la fila U. -/
import PuentesSalida
namespace EnlaceSalida
open SalidaIndice Salidas SieteRelojes Copa CotaRama

theorem datos {c : Nat} (hc : c=3 ∨ c=5) :
    2≤pasos c ∧ testigo c%4=3 ∧ testigo c%8=(if c=3 then 7 else 3) := by
  rcases hc with rfl|rfl <;> decide

theorem residuo {c v : Nat} (hc : c=3 ∨ c=5)
    (hv : v%2^(pasos c)=testigo c) :
    v%4=3 ∧ iterar (pasos c) (v-1)=iterar (pasos c) (3^(distancia c)*v-1) := by
  obtain ⟨hp,hm,_⟩ := datos hc
  have ho : v%4=3 := by
    rw [←Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 hp),hv,hm]
  have ht : 1≤v := by omega
  have hu : 1≤3^(distancia c)*v := Nat.mul_pos (Nat.pow_pos (by decide)) ht
  refine ⟨ho,Eq.symm (unir hc ?_ ?_)⟩
  · rw [Nat.sub_add_cancel ht,hv]
  rw [Nat.sub_add_cancel ht,Nat.sub_add_cancel hu]

theorem trasladar {c v : Nat} (hc : c=3 ∨ c=5)
    (hv : v%2^(pasos c)=testigo c) : Une (distancia c) v :=
  ⟨_,_,(residuo hc hv).2⟩

theorem identificar {v e : Nat} (hh : v%4=3) (hd : 3^(2+e) ∣ v) :
    ∃ i, v=U i ∧ 3^e ∣ 4*i+3 := by
  obtain ⟨u,hu⟩ := hd
  rw [Nat.pow_add,Nat.mul_assoc,show 3^2=9 by decide] at hu
  let i := (3^e*u)/4
  refine ⟨i,?_,u,?_⟩
  · unfold U i; omega
  unfold i; omega

set_option exponentiation.threshold 650 in
theorem salida_real {c k n : Nat} (hc : c=3 ∨ c=5) (hk : 768≤k)
    (hw : Residuo c k n) :
    let v := 3^(desfase c k-distancia c)*n
    ∃ i, v=U i ∧ 3^613 ∣ 4*i+3 ∧ Une (distancia c) (U i) ∧
      Junta (P i) (destino (P i) (distancia c/2)) := by
  intro v
  have hh := (residuo hc hw).1
  have hq : 615≤desfase c k-distancia c := by
    unfold desfase distancia
    split <;> omega
  have hd : 3^(2+613) ∣ v := Nat.dvd_trans (Nat.pow_dvd_pow 3 hq) (Nat.dvd_mul_right _ _)
  obtain ⟨i,he,hi⟩ := identificar (v:=v) hh hd
  have hj : Une (distancia c) (U i) := by rw [←he]; exact trasladar hc hw
  refine ⟨i,he,hi,hj,?_⟩
  have hl : 1≤distancia c := by unfold distancia; split <;> decide
  have hf := traduccion i (distancia c-1)
  rw [Nat.sub_add_cancel hl] at hf
  exact hf.mp hj

#print axioms salida_real


theorem visita (k : Nat) :
    ∃ c i, (c=3 ∨ c=5) ∧ i<2^(pasos c-3) ∧ ∀ j,
      let r := i+2^(pasos c-3)*j
      let v := 9^r*U k
      v%2^(pasos c)=testigo c ∧ Une (distancia c) v ∧
      Junta (destino (P k) r) (destino (P k) (r+distancia c/2)) := by
  obtain ⟨c,hc,he⟩ : ∃ c, (c=3 ∨ c=5) ∧ U k%8=testigo c%8 := by
    by_cases h : U k%8=7
    · exact ⟨3,Or.inl rfl,h⟩
    have hh : U k%8=3 := by unfold U at *; omega
    exact ⟨5,Or.inr rfl,hh⟩
  have hl : 3≤pasos c := by unfold pasos; split <;> decide
  have hh := (SalidaIndice.ficha hc).2.1
  obtain ⟨i,q,hi,hq⟩ := Banda.acotado (k:=pasos c-3) (by unfold U; omega : U k%2=1)
    he (by rw [Nat.sub_add_cancel hl]; exact hh)
  refine ⟨c,i,hc,hi,?_⟩
  intro j r v
  have hr : v%2^(pasos c)=testigo c := by
    unfold v
    rw [←Nat.sub_add_cancel hl,Banda.periodo,show r=i+2^(pasos c-3)*j by rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      hq,Nat.add_mul_mod_self_left,Nat.sub_add_cancel hl,Nat.mod_eq_of_lt hh]
  have ha := trasladar hc hr
  refine ⟨hr,ha,?_⟩
  obtain ⟨l,hl⟩ := familia k r
  have hs := escala (P k) r
  rw [hl,←forma,←forma] at hs
  have hp (a : Nat) : V a=3*U a := by unfold V U; omega
  rw [hp,hp,Nat.mul_left_comm] at hs
  have hv : U l=v := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) hs
  rw [←concatenar (P k) r (distancia c/2),hl]
  have hx := traduccion l (distancia c-1)
  rw [Nat.sub_add_cancel (by unfold distancia; split <;> decide : 1≤distancia c),hv] at hx
  exact hx.mp ha

#print axioms visita


theorem dos (k : Nat) : iterar 2 (U k-1)=P k := by
  unfold U P
  simp only [iterar,T]
  split <;> split <;> omega

theorem a_p {k c : Nat} (hc : c=3 ∨ c=5)
    (hw : U k%2^(pasos c)=testigo c) :
    iterar (pasos c-2) (P k)=iterar (pasos c-2) (destino (P k) (distancia c/2)) := by
  have hp := (datos hc).1
  have he := (residuo hc hw).2
  have ht : 3^(distancia c)*U k-1=4*destino (P k) (distancia c/2) := by
    have h1 : distancia c=2*(distancia c/2)+1 := by unfold distancia; split <;> decide
    conv => lhs; rw [h1,Nat.pow_succ,Nat.pow_mul,Nat.mul_assoc,
        show 3*U k=V k by unfold V U; omega,forma,show 3^2=9 by decide,←escala,Nat.add_sub_cancel]
  rw [ht,←Nat.add_sub_of_le hp,sumar,sumar 2 _ (4*_),
    dos,show iterar 2 (4*destino (P k) (distancia c/2))=destino (P k) (distancia c/2)
      from dobles 2 _] at he
  exact he

#print axioms a_p
end EnlaceSalida
