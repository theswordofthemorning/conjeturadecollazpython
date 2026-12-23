import CodexBSubfamiliaConMitad
import CodexBCartografia

/- Codex B · La distancia al menor no tiene cota constante. En dos
   padres fijos, el mismo vector exige cada vez más relevos. -/
namespace CodexBLejosDelMenor
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBPosicionDeLaMitad
open CodexBAlcanceDeUnRelevo (radio margen temprano)
open CodexBCadenaDeRelevos (cadena arma)
open CodexBDistanciaDeLaRed (reduce)
open CodexBCartografia (anota marca)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m b n x y k e : ℕ}

theorem paso (p : viajero x) (k : ℕ) : radio 45 x k<radio 45 x (k+1) := by
  have a := (margen 45 x k).1
  have v := temprano.mpr ((CodexBUmbralExacto.fechas.mpr (le_refl 45)) _
    (CodexBUmbralDeVentanas.despues p (by omega : 1≤radio 45 x k)))
  rw [radio]
  omega

theorem recta (u : 2^m∣x+1) (l : 25+20*k≤m) : radio 45 x k=45+20*k := by
  induction k with
  | zero => simp [radio]
  | succ k ih =>
    have h := ih (by omega)
    have d := trazo u (by omega : radio 45 x k≤m)
    have t := dvd_trans (Nat.pow_dvd_pow 3 (by omega : 26≤radio 45 x k)) d
    rw [CodexBCapa25.veinte t,h]
    omega

theorem radio_mitad (a : Zona m b x) (l : 26+20*k≤m) :
    radio 45 (x/2) k=45+20*k := by
  obtain ⟨c,g⟩ := a.unos
  rw [show m=m-1+1 by omega,pow_succ',mul_assoc] at g
  exact recta (show 2^(m-1)∣x/2+1 from ⟨c,by omega⟩) (by omega)

theorem vector (a : Zona m b x) : anota x (m+2) (x/2) (m+1) (1,0) := by
  obtain ⟨h,f,g⟩ := encuentro a
  exact ⟨h,by ext <;> simp [marca,f,g]⟩

theorem lejos (a : Zona m b x) (q : y<x) (p : cadena 45 k x y)
    (d : 45*k≤b) : m+2≤25+20*k := by
  cases k with
  | zero => rw [cadena] at p;omega
  | succ k =>
    obtain ⟨u,v,t,i,r,j,s,h⟩ := reduce p
    have f := cerca a q (by have := s.trans (margen _ _ _).2;omega : j≤b) h
    by_contra! w
    rw [recta a.unos (by omega)] at r
    omega

theorem sale (a : Zona m b x) (h : m=44+20*n+e) (g : e≤1) :
    cadena 45 (2*n+2+e) x (x/2) := by
  obtain ⟨_,_,p,q,_⟩ := padres a
  have u : m+2≤radio 45 x (n+1) := by
    rcases Nat.eq_zero_or_pos e with f|f
    · have l := paso p n
      rw [recta a.unos (by omega : 25+20*n≤m)] at l
      omega
    rw [recta a.unos (by omega)]
    omega
  have v : m+1≤radio 45 (x/2) (n+e) := by
    rcases Nat.eq_zero_or_pos e with f|f
    · rw [radio_mitad a (by omega)]
      omega
    have l := paso q n
    rw [radio_mitad a (by omega : 26+20*n≤m)] at l
    rw [show e=1 by omega]
    omega
  rw [show 2*n+2+e=(n+1+(n+e))+1 by omega]
  exact arma p q ⟨_,_,rfl,_,u,_,v,(encuentro a).1⟩

theorem arbitrario (n : ℕ) :
    ∃ v<2^(30+20*n), ∀ t,
      let x := 65535+589824*(3^(45*(n+1)-2)*(v+2^(30+20*n)*t))
      x%589824=65535 ∧ (x/2)%589824=327679 ∧
      (∀ y k, y<x → k≤n+1 → ¬cadena 45 k x y) ∧
      cadena 45 (2*n+2) x (x/2) ∧
      anota x (46+20*n) (x/2) (45+20*n) (1,0) ∧
      ∀ i, 0 < i → i≤46+20*n → x < iterar i x := by
  obtain ⟨v,g,d⟩ := CodexBSubfamiliaConMitad.elige (m:=44+20*n) (b:=45*(n+1))
    (L:=2) (u:=0) (by omega) (by omega) (by decide) (by decide) (by decide)
  have f : 44+20*n-16+2=30+20*n := by omega
  rw [f] at g
  refine ⟨v,g,fun t=>?_⟩
  have a := (d t).1
  unfold CodexBSubfamiliaConMitad.X at a
  rw [f] at a
  obtain ⟨z,w,_⟩ := padres a
  have j := vector a
  have l := alta a
  rw [show 44+20*n+2=46+20*n by omega,show 44+20*n+1=45+20*n by omega] at j
  rw [show 44+20*n+2=46+20*n by omega] at l
  refine ⟨z,w,?_,sale a (n:=n) (e:=0) (by omega) (by decide),j,l⟩
  intro y k q s p
  have := lejos a q p (by omega)
  omega

end CodexBLejosDelMenor
#print axioms CodexBLejosDelMenor.recta
#print axioms CodexBLejosDelMenor.lejos
#print axioms CodexBLejosDelMenor.sale
#print axioms CodexBLejosDelMenor.arbitrario
