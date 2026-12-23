import CodexBRectasConUnaV

/- Codex B · Si se adelanta el coste de llegar a la mitad, hay que
   buscar después de la V. Antes queda una sola posición accesible.
   La red anterior conserva al viajero entre sus mínimos. -/
namespace CodexBMasAllaDeLosPatrones
open Salidas (T iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero continua)
open CodexBRectasConUnaV
open CodexBLongitudDelVector (distancia precio coste mitad exacta punto)
open CodexBAlcanceDeUnRelevo (radio margen)
open CodexBCadenaDeRelevos (cadena)
open CodexBDistanciaDeLaRed (reduce)
open CodexBRedDeOmar (Minima)
open CodexBUnicaEnLaCapa (unica)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {b m x y v n i j k : ℕ}
set_option maxHeartbeats 3000000

theorem tarde (a : Lista m b x) (p : viajero y) (c : y<x) (h : 45*k≤b)
    (r : cadena 45 k x y) (s : k<distancia m) :
    ∃ i j, m+2 < i ∧ i≤45*k ∧ j≤45*k ∧ iterar i x = iterar j y := by
  cases k with
  | zero => rw [cadena] at r;omega
  | succ k =>
    obtain ⟨l,t,e,i,g,j,d,f⟩ := reduce r
    have u := g.trans (margen _ _ _).2
    have w := d.trans (margen _ _ _).2
    refine ⟨i,j,?_,by omega,by omega,f⟩
    by_contra! q
    have l₀ := a.largo
    obtain ⟨v,E⟩ := a.origen15
    have J := Cota.tope j y
    obtain ⟨L,rfl,F⟩ := unica (by omega) a.impares a.pares E p c q f.symm (by omega)
    obtain ⟨_,_,P,Q,_⟩ := padres a
    have o := (coste P a.impares).2 l (L ▸ g)
    have z := (coste Q (mitad a.impares (by omega))).2 t (by omega)
    unfold distancia at s;omega

theorem exacta_sin_marca (a : Lista m b x) (h : 45*(distancia m-1)≤b) :
    cadena 45 (distancia m) x (x/2) ∧
    ∀ k, cadena 45 k x (x/2) → distancia m≤k := by
  obtain ⟨_,_,p,q,r,s⟩ := padres a
  have t := a.largo
  have g := (exacta p q (by omega) a.impares a.pares).1
  refine ⟨CodexBDistanciaConCoordenadas.olvida g,fun k w=>?_⟩
  by_contra! e
  cases k with
  | zero => rw [cadena] at w;omega
  | succ k =>
    obtain ⟨l,o,H,i,g₁,j,g₂,f⟩ := reduce w
    have u := g₁.trans (margen _ _ _).2
    have v := g₂.trans (margen _ _ _).2
    have l₀ : m+2 ≤ i := by
      by_contra! z₄
      obtain ⟨_,E⟩ := a.origen15
      have := Cota.tope j (x/2)
      have := (unica (by omega) a.impares a.pares E q s (by omega) f.symm (by omega)).1
      omega
    have J : m+1≤j := by
      by_contra! z₄
      have z := continua (punto a.impares a.pares (by omega)).1 (i-(m+2))
      rw [show m+2+(i-(m+2)) = i by omega,f] at z
      have pos : 0<x/2 := by have := CodexBEncuentroDieciseis.grande q;omega
      exact ((Nat.pow_le_pow_right (by decide : 0<3)
        (by omega : m+1+(i-(m+2))≤b)).trans r).not_gt
        (CodexBEscalaDeLaV.repeticion pos (by omega) z)
    have c := (coste p a.impares).2 l (l₀.trans g₁)
    have d := (coste q (mitad a.impares (by omega))).2 o (by omega)
    unfold distancia at e;omega

theorem lejos (a : Lista m b x) (c : y<x) (h : 45*k≤b)
    (l : k≤precio m) : ¬cadena 45 k x y := by
  intro w
  cases k with
  | zero => rw [cadena] at w;omega
  | succ k =>
    obtain ⟨p,q,t,i,r,j,s,f⟩ := reduce w
    have o := s.trans (margen _ _ _).2
    have g := Cota.tope j y
    obtain ⟨_,_,u,_⟩ := padres a
    have d : i<m+2 := by
      by_contra! z
      have := (coste u a.impares).2 p (z.trans r)
      omega
    obtain ⟨v,E⟩ := a.origen15
    have := a.largo
    have := CodexBUnicaEnLaCapa.fecha (by omega) a.impares a.pares E c d.le f.symm (by omega)
    omega

theorem conserva (a : Lista m b x) (h : 180≤b) (t : 104≤m) : Minima x := by
  by_contra g
  obtain ⟨y,q,w⟩ := CodexBCuatroEnlaces.cuatro (padres a).2.2.1 g
  exact lejos a q h (by unfold precio;omega) w

theorem descarta (a : Lista m b x) : CodexBCincoDescartes.Descarta x (x/2) ∧
    ∀ i, 0 < i → i≤m+2 → x < iterar i x := by
  have t := a.largo
  have := (padres a).2.2.2.2.2
  have f := (CodexBPrimeraTrasLaRacha.descarta_mitad
    (by omega : 0<m) a.impares a.pares (by have := (padres a).1;omega)).1
  have z : CodexBProlongaLaAltura.altas 0 x := fun _ i j=>by omega
  have r := CodexBPrimeraBanda.fuerza (a:=m) z (by
    rw [iterar];exact ⟨by omega,a.impares,a.pares⟩)
  rw [zero_add] at r
  exact ⟨f,CodexBProlongaLaAltura.supera r (by omega)⟩

end CodexBMasAllaDeLosPatrones
#print axioms CodexBMasAllaDeLosPatrones.tarde
#print axioms CodexBMasAllaDeLosPatrones.exacta_sin_marca
#print axioms CodexBMasAllaDeLosPatrones.lejos
#print axioms CodexBMasAllaDeLosPatrones.conserva
#print axioms CodexBMasAllaDeLosPatrones.descarta
