import CodexBLejosDelMenor
import CodexBDistanciaConCoordenadas

/- Codex B · Cada entero a partir de dos es la longitud mínima para
   levantar el mismo vector entre los dos mismos padres. -/
namespace CodexBLongitudDelVector
open Salidas (T iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBPosicionDeLaMitad
open CodexBAlcanceDeUnRelevo (radio)
open CodexBLejosDelMenor (paso recta radio_mitad vector)
open CodexBImpulsoDelUltimo (racha)
open CodexBCartografia
open CodexBDistanciaConCoordenadas (reduce arma)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m b n x y i j k l e : ℕ}

theorem primeras (t : 0<m) (u : 2^m∣x+1) (d : 2∣iterar m x)
    (p : anota x i y j (1,0)) : m+2 ≤ i ∧ m+1≤j := by
  obtain ⟨q,w⟩ := p
  have o := congrArg Prod.fst w
  have r := congrArg Prod.snd w
  simp only [Prod.fst_sub,Prod.snd_sub,marca] at o r
  have a := Cota.tope j y
  by_cases h : i≤m
  · rw [(racha u h).2] at r;omega
  by_cases c : i=m+1
  · have v : j=m := by omega
    have H : peso m y=m := by
      rw [v,c,Cota.sumaPeso,(racha u le_rfl).2] at r
      rw [v] at a;omega
    have g := (CodexBPrimeraTrasLaRacha.altura t u).1
    have z := (CodexBPrimeraTrasLaRacha.altura t (CodexBPrimeraTrasLaRacha.impar H)).1
    rw [v,c,CodexBVisita.paso,T] at q
    split_ifs at q <;> omega
  omega

def precio (m : ℕ) := (m-24)/20
def distancia (m : ℕ) := precio m+precio (m-1)+1

theorem coste (p : viajero x) (u : 2^m∣x+1) :
    m+2≤radio 45 x (precio m) ∧ ∀ k, m+2≤radio 45 x k → precio m≤k := by
  unfold precio
  constructor
  · by_cases c : 25+20*((m-24)/20)≤m
    · rw [recta u c];omega
    by_cases a : (m-24)/20=0
    · have := (CodexBAlcanceDeUnRelevo.margen 45 x ((m-24)/20)).1
      omega
    obtain ⟨r,h⟩ := Nat.exists_eq_succ_of_ne_zero a
    rw [h,Nat.succ_eq_add_one]
    have w := paso p r
    rw [recta u (by omega : 25+20*r≤m)] at w
    omega
  intro k e
  by_contra! f
  rw [recta u (by omega)] at e
  omega

theorem mitad (u : 2^m∣x+1) (t : 0<m) : 2^(m-1)∣x/2+1 := by
  obtain ⟨c,s⟩ := u
  rw [show m=m-1+1 by omega,pow_succ',mul_assoc] at s
  exact ⟨c,by omega⟩

theorem punto (u : 2^m∣x+1) (d : 4∣iterar m x) (t : 0<m) :
    anota x (m+2) (x/2) (m+1) (1,0) := by
  have z := CodexBPrimeraTrasLaRacha.altura t u
  have f : peso (m+2) x=m := by
    rw [Cota.sumaPeso,(racha u le_rfl).2]
    simp only [peso,T]
    split_ifs <;> omega
  have g : peso (m+1) (x/2)=m := by
    rw [show m+1=m-1+2 by omega,Cota.sumaPeso,(racha (mitad u t) le_rfl).2]
    simp only [peso,T]
    split_ifs <;> omega
  exact ⟨CodexBPrimeraTrasLaRacha.mitad t u d,by ext <;> simp [marca,f,g]⟩

theorem exacta (p : viajero x) (q : viajero (x/2)) (t : 0<m)
    (u : 2^m∣x+1) (d : 4∣iterar m x) :
    Ruta (ventana 45) x (x/2) (distancia m) (1,0) ∧
    ∀ k, Ruta (ventana 45) x (x/2) k (1,0) → distancia m≤k := by
  obtain ⟨r,h⟩ := coste p u
  obtain ⟨s,g⟩ := coste q (mitad u t)
  rw [show m-1+2=m+1 by omega] at s g
  unfold distancia
  refine ⟨arma p q ⟨_,_,rfl,_,r,_,s,punto u d t⟩,?_⟩
  intro k a
  cases k with
  | zero =>
    have f := CodexBDistanciaConCoordenadas.olvida a
    rw [CodexBCadenaDeRelevos.cadena] at f
    have := CodexBEncuentroDieciseis.grande p
    omega
  | succ k =>
    obtain ⟨i,j,rfl,l,f,z,w,a⟩ := reduce a
    have o := primeras t u (dvd_trans (by decide : 2∣4) d) a
    exact Nat.succ_le_succ (Nat.add_le_add (h _ (o.1.trans f)) (g _ (o.2.trans w)))

end CodexBLongitudDelVector
#print axioms CodexBLongitudDelVector.primeras
#print axioms CodexBLongitudDelVector.coste
#print axioms CodexBLongitudDelVector.punto
#print axioms CodexBLongitudDelVector.exacta
