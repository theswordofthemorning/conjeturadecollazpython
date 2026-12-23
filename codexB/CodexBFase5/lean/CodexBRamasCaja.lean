import CodexBSubidaPar

/- Codex B · Simultaneidad de visita en la primera fecha permitida
   y ausencia de reuniones bajo un techo fijado de antemano. -/
namespace CodexBRamasCaja
open Salidas Reinicios CodexBVisita CodexBFila CodexBPrimerExceso CodexBSubidaPar
variable {x y b i j a K v h D n C s : ℕ}

def fecha (a : ℕ) := if a%3=0 then 1 else 0
def espera (K : ℕ) := 2*(4*(K+1)+2)

theorem inicial (p : Admite a) : fecha a≤1 ∧
    iterar (fecha a) a%3≠0 ∧ peso (fecha a) a=fecha a := by
  unfold fecha
  split
  · have t := trito p.1 0
    exact ⟨le_rfl,t,by simp [peso,p.1]⟩
  exact ⟨by decide,by rwa [iterar],rfl⟩

theorem misma (e : x=RelojPar.origen a K v) (q : 2≤K) :
    x%589824=a%589824 ∧ x%2=a%2 ∧ x%3=a%3 := by
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le q
  rw [e,RelojPar.origen,r,pow_add, mul_assoc (3^2)]
  omega

theorem traslado (p : Admite a) (e : x=RelojPar.origen a K v) (r : h=fecha a)
    (f : iterar n y=iterar h a) (w : peso n y=K+h) :
    iterar n (y+2^(n+(16-h))*v)=iterar h x := by
  obtain ⟨l,_,u⟩ := inicial p
  rw [←r] at l u
  have z : x=a+2^h*(3^K*(2^(16-h)*v)) := by
    rw [e,RelojPar.origen]
    conv => lhs;rw [show 16=h+(16-h) by omega,pow_add]
    ring
  rw [z,pow_add,mul_assoc,(alzar n _ _).1,(alzar h _ _).1,u,w,f,pow_add]
  ring

theorem doble (p : Admite a) (K s : ℕ) :
    ∃ v n, 0<v ∧ n≤4*(K+1) ∧ ∀ j,
      let r := v+2^s*3^(espera K)*j
      let x := RelojPar.origen a K r
      (2^s ∣ iterar 16 x+1) ∧
      (∃ y, 0<y ∧ y<x ∧ iterar (espera K+n) y=iterar (fecha a) x) := by
  obtain ⟨l,u,_⟩ := inicial p
  obtain ⟨z,n,c,f,w⟩ := inversa u (K+fecha a)
  obtain ⟨v,g,R⟩ := dos_restos (iterar 16 a+1) (peso 16 a+K) (z+1)
    (n+(16-fecha a)) s (espera K)
  refine ⟨v,n,g,by omega,?_⟩
  intro j
  let r := v+2^s*3^(espera K)*j
  have t : 1<RelojPar.origen a K r := by
    have : 0<3^K*r := by unfold r;positivity
    unfold RelojPar.origen
    omega
  obtain ⟨b,d⟩ := R j
  constructor
  · rw [(RelojPar.salida rfl).1,add_right_comm]
    exact b
  apply empuja t (traslado p rfl rfl f w) l (by omega)
  rw [add_right_comm]
  exact d

theorem incompatible (g : Activo b x) (l : 0<y) (m : y<x)
    (c : iterar i y=iterar j x)
    (u : ∀ k≤i, iterar k y≤b) (w : ∀ k≤j, iterar k x≤b) : False := by
  obtain ⟨z,_,_,f,r⟩ := g
  have d := CodexBPermanencia.tras (i:=j) (fun _ h=>w _ h.le) f
  rw [←c] at d
  exact r y l m (CodexBPrimerExceso.desde (fun _ h=>u _ h.le) d)

theorem exacto (p : Admite x) (e : iterar i y=iterar (fecha x) x)
    (l : 0<y) (m : y<x) : Primera x (fecha x) ∧
      clave (iterar (fecha x) x)=(if x%3=0 then 3*x+1 else x) := by
  unfold fecha at *
  split at e
  · rename_i t
    rw [ite_eq_left t,ite_eq_left t]
    refine ⟨(exacta (by omega) (i:=0)).mpr ⟨tres t,?_⟩,?_⟩
    · exact lt_of_le_of_lt (CodexBIdentidad.least (y:=y) ⟨i,e⟩) m
    change clave (T x)=_
    unfold Admite at p
    unfold clave T
    split_ifs <;> omega
  rename_i t
  rw [ite_eq_right t,ite_eq_right t]
  refine ⟨⟨⟨y,l,m,i,e⟩,fun _ h=>by omega⟩,?_⟩
  change clave x=x
  unfold Admite at p
  unfold clave
  split <;> omega

end CodexBRamasCaja

#print axioms CodexBRamasCaja.inicial
#print axioms CodexBRamasCaja.misma
#print axioms CodexBRamasCaja.traslado
#print axioms CodexBRamasCaja.doble
#print axioms CodexBRamasCaja.incompatible
#print axioms CodexBRamasCaja.exacto
