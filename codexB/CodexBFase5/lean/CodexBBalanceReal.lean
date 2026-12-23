import CodexBSaldoCompleto

/- Codex B · Cada baja de la lista abierta corresponde exactamente
   a una unión de componentes o al cierre de un ciclo. No se exige
   que la etiqueta retirada en la fusión sea la del registro abierto. -/
namespace CodexBBalanceReal
open Salidas CodexBPrimerExceso CodexBComponente CodexBListaCompleta
open CodexBSaldoCompleto CodexBVuelta CodexBTechoFisico Finset
variable {b x y n : ℕ}

def bajas (b : ℕ) := lista b \ lista (b+1)
def salidas (b : ℕ) := CodexBSaldo.lista b \ CodexBSaldo.lista (b+1)
def cierres (b : ℕ) := cumbres (b+1) \ cumbres b

theorem baja : x∈bajas b ↔ Pierde b x := by rw [bajas,mem_sdiff,mem,mem];rfl

theorem sale : x∈salidas b ↔ SaleDeLista b x := by
  rw [salidas,mem_sdiff,CodexBSaldo.mem,CodexBSaldo.mem]
  rfl

theorem cierra : n∈cierres b ↔ 2*n=b+1 ∧ Vuelta n := by
  rw [cierres,mem_sdiff,en,en]
  exact ⟨fun ⟨⟨l,h⟩,m⟩=>⟨by by_contra! q;exact m ⟨by omega,h⟩,h⟩,
    fun ⟨l,h⟩=>⟨⟨l.le,h⟩,fun t=>by have := t.1;omega⟩⟩

theorem nace (b : ℕ) :
    lista (b+1) \ lista b=CodexBSaldo.lista (b+1) \ CodexBSaldo.lista b := by
  ext x
  rw [mem_sdiff,mem_sdiff,mem,mem,CodexBSaldo.mem,CodexBSaldo.mem]
  constructor
  · rintro ⟨p,q⟩
    have l : x=b+1 := by
      have := p.2.1
      by_contra! h
      exact q (p.desciende (by omega) (by omega))
    have u := CodexBComponenteAbierta.admite p
    subst x
    exact ⟨CodexBPrimerExceso.nace u,fun v=>q (CodexBComponenteAbierta.libre v)⟩
  rintro ⟨p,q⟩
  refine ⟨CodexBComponenteAbierta.libre p,?_⟩
  intro h
  exact q (activo p h.2.1 (by omega))

theorem balance (b : ℕ) : (bajas b).card+(cierres b).card=(salidas b).card := by
  have g : cumbres b ⊆ cumbres (b+1) := by
    intro n h
    obtain ⟨m,t⟩ := en.mp h
    exact en.mpr ⟨by omega,t⟩
  have h := card_sdiff_add_card_eq_card g
  have a := card_sdiff_add_card_inter (lista (b+1)) (lista b)
  have c := card_sdiff_add_card_inter (lista b) (lista (b+1))
  have d := card_sdiff_add_card_inter (CodexBSaldo.lista (b+1)) (CodexBSaldo.lista b)
  have e := card_sdiff_add_card_inter (CodexBSaldo.lista b) (CodexBSaldo.lista (b+1))
  rw [nace,inter_comm,cuenta (b+1)] at a
  rw [inter_comm] at d
  have := cuenta b
  unfold bajas salidas cierres
  omega

theorem maximo (b : ℕ) : (salidas b).card≤1 :=
  card_le_one.mpr (fun _ g _ h=>unico_por_altura (sale.mp g) (sale.mp h))

theorem unico (h : Pierde b x) (u : Pierde b y) : x=y := by
  have e := balance b
  have q := maximo b
  exact card_le_one.mp (by omega : (bajas b).card≤1) _ (baja.mpr h) _ (baja.mpr u)

def Fusion (b : ℕ) := (b+1)%6=2 ∧ ¬Vuelta ((b+1)/2)

theorem cuando (b : ℕ) : (∃ x, Pierde b x) ↔ Fusion b := by
  have h := balance b
  have q := maximo b
  constructor
  · rintro ⟨x,m⟩
    have p : 0<(bajas b).card := card_pos.mpr ⟨x,baja.mpr m⟩
    obtain ⟨y,g⟩ := card_pos.mp (by omega : 0<(salidas b).card)
    have a := altura (sale.mp g)
    refine ⟨a,fun t=>?_⟩
    have v : 0<(cierres b).card := card_pos.mpr ⟨_,cierra.mpr ⟨by omega,t⟩⟩
    omega
  rintro ⟨m,t⟩
  obtain ⟨x,v⟩ := (CodexBTechoFisico.paso b).mpr m
  have p : 0<(salidas b).card := card_pos.mpr ⟨x,sale.mpr v⟩
  have d : (cierres b).card=0 := by
    by_contra! l
    obtain ⟨n,r⟩ := card_pos.mp (Nat.pos_of_ne_zero l)
    obtain ⟨e,a⟩ := cierra.mp r
    exact t (by rw [show (b+1)/2=n by omega];exact a)
  obtain ⟨y,g⟩ := card_pos.mp (by omega : 0<(bajas b).card)
  exact ⟨y,baja.mp g⟩

end CodexBBalanceReal

#print axioms CodexBBalanceReal.balance
#print axioms CodexBBalanceReal.unico
#print axioms CodexBBalanceReal.cuando
